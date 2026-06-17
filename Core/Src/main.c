/* USER CODE BEGIN Header */
/**
  ******************************************************************************
  * @file           : main.c
  * @brief          : ADC pulse capture + Modbus RTU on USART2 + COMP1 + DAC1
  *                   Modbus TX — non-blocking (HAL_UART_Transmit_IT)
  ******************************************************************************
  */
/* USER CODE END Header */

#include "main.h"
#include <string.h>

/* USER CODE BEGIN Includes */
/* USER CODE END Includes */

/* USER CODE BEGIN PD */
#define ADC_BUF_LEN              256U

#define VREF                     3.3f
#define R_SHUNT                  0.95f
#define ADC_MAX                  4095.0f
#define SIGNAL_TIMEOUT_MS        1000U

#define MODBUS_SLAVE_ADDR        0x01U
#define MODBUS_FUNC_READ_HOLDING 0x03U
#define MODBUS_MAX_REGS          5U
#define MODBUS_RX_BUF_LEN        64U
#define MODBUS_TX_BUF_LEN        64U
#define MODBUS_FRAME_GAP_MS      4U

#define MODBUS_EX_ILLEGAL_FUNC   0x01U
#define MODBUS_EX_ILLEGAL_ADDR   0x02U
#define MODBUS_EX_ILLEGAL_VALUE  0x03U

#define PULSE_MIN_US             10U
#define PULSE_JUMP_FACTOR        10U
#define PERIOD_JUMP_FACTOR       2U

#define ALARM_GPIO_PORT          ALARM_GPIO_Port
#define ALARM_GPIO_PIN           ALARM_Pin

#define DAC_OVERCURRENT_CODE     3100U
#define OVERCURRENT_LIMIT_MA     2.5f
#define ALARM_PULSE_WIDTH_US     300U
/* USER CODE END PD */

/* Private variables ---------------------------------------------------------*/
ADC_HandleTypeDef hadc1;
DMA_HandleTypeDef hdma_adc1;

COMP_HandleTypeDef hcomp1;

DAC_HandleTypeDef hdac1;

TIM_HandleTypeDef htim2;

UART_HandleTypeDef huart2;

/* USER CODE BEGIN PV */
static volatile uint8_t  capture_active         = 0U;
static volatile uint8_t  capture_done           = 0U;
static volatile uint32_t capture_sum            = 0U;
static volatile uint16_t capture_peak           = 0U;
static volatile uint16_t capture_count          = 0U;

static volatile uint16_t adc_buffer[ADC_BUF_LEN];
static volatile uint8_t  adc_half_ready         = 0U;
static volatile uint8_t  adc_full_ready         = 0U;

static volatile uint16_t adc_result             = 0U;
static volatile float    voltage                = 0.0f;
static volatile float    current_mA             = 0.0f;
static volatile float    current_peak_mA        = 0.0f;
static volatile uint32_t adc_last_tick          = 0U;

static volatile uint32_t pulse_width_ticks      = 0U;
static volatile uint32_t pulse_period_ticks     = 0U;
static volatile uint16_t pulse_width_us         = 0U;
static volatile uint16_t pulse_width_us_raw     = 0U;
static volatile uint32_t pulse_period_prev      = 0U;
static volatile uint16_t pulse_width_prev       = 0U;

static volatile uint32_t modbus_last_byte_tick  = 0U;
static volatile uint8_t  modbus_rx_len          = 0U;
static volatile uint8_t  modbus_rx_ready        = 0U;
/* tx_busy: 1 — передача идёт, нельзя стартовать новую */
static volatile uint8_t  modbus_tx_busy         = 0U;
static volatile uint8_t  comp_overcurrent       = 0U;

static uint16_t modbus_regs[MODBUS_MAX_REGS];
static uint8_t  modbus_rx_buf[MODBUS_RX_BUF_LEN];
static uint8_t  modbus_tx_buf[MODBUS_TX_BUF_LEN];
static uint8_t  modbus_tx_len                   = 0U;
static uint8_t  uart_rx_byte                    = 0U;
/* USER CODE END PV */

void SystemClock_Config(void);
static void MX_GPIO_Init(void);
static void MX_DMA_Init(void);
static void MX_ADC1_Init(void);
static void MX_TIM2_Init(void);
static void MX_USART2_UART_Init(void);
static void MX_COMP1_Init(void);
static void MX_DAC1_Init(void);

/* USER CODE BEGIN PFP */
static uint16_t Modbus_CRC16(const uint8_t *buf, uint8_t len);
static void     Modbus_Process(void);
static void     Modbus_SendResponse(uint8_t len);
static void     Modbus_SendException(uint8_t slave, uint8_t func, uint8_t ex_code);
static void     Modbus_ResetRxState(void);
static void     Process_Block(const uint16_t *buf, uint16_t len);
static void     UpdateMeasuredValues(void);
static void     UpdateModbusRegisters(void);
static void     UpdateAlarmOutput(void);
static uint8_t  IsPulseValid(uint32_t period, uint32_t width, uint16_t width_us);
static void     StartAdcCapture(void);
static void     StopAdcCaptureAndFinalize(void);
/* USER CODE END PFP */

/* USER CODE BEGIN 0 */
static void Process_Block(const uint16_t *buf, uint16_t len)
{
    if (!capture_active)
    {
        return;
    }

    for (uint16_t i = 0U; i < len; i++)
    {
        uint16_t v = buf[i];
        capture_sum += v;

        if (v > capture_peak)
        {
            capture_peak = v;
        }

        capture_count++;
    }
}

static uint8_t IsPulseValid(uint32_t period, uint32_t width, uint16_t width_us)
{
    if ((period == 0U) || (width == 0U) || (width > period))
    {
        return 0U;
    }

    if (width_us < PULSE_MIN_US)
    {
        return 0U;
    }

    if ((pulse_width_prev != 0U) && (pulse_period_prev != 0U))
    {
        uint32_t p_min = (pulse_period_prev < period) ? pulse_period_prev : period;
        uint32_t p_max = (pulse_period_prev > period) ? pulse_period_prev : period;

        if (p_max <= (PERIOD_JUMP_FACTOR * p_min))
        {
            uint16_t w_min = (pulse_width_prev < width_us) ? pulse_width_prev : width_us;
            uint16_t w_max = (pulse_width_prev > width_us) ? pulse_width_prev : width_us;

            if ((w_min > 0U) && (w_max >= (uint32_t)(PULSE_JUMP_FACTOR * w_min)))
            {
                return 0U;
            }
        }
    }

    return 1U;
}

static void StartAdcCapture(void)
{
    HAL_ADC_Stop_DMA(&hadc1);

    capture_sum    = 0U;
    capture_peak   = 0U;
    capture_count  = 0U;
    capture_done   = 0U;
    capture_active = 1U;

    HAL_ADC_Start_DMA(&hadc1, (uint32_t *)adc_buffer, ADC_BUF_LEN);
}

static void StopAdcCaptureAndFinalize(void)
{
    if (!capture_active)
    {
        return;
    }

    capture_active = 0U;

    uint16_t remaining = (uint16_t)__HAL_DMA_GET_COUNTER(&hdma_adc1);
    uint16_t filled    = (uint16_t)(ADC_BUF_LEN - remaining);

    if (filled < 4U)
    {
        return;
    }

    for (uint16_t i = 0U; i < filled; i++)
    {
        uint16_t v = adc_buffer[i];
        capture_sum += v;

        if (v > capture_peak)
        {
            capture_peak = v;
        }

        capture_count++;
    }

    capture_done = 1U;
}

static void UpdateMeasuredValues(void)
{
    if (!(capture_done && (capture_count > 0U)))
    {
        return;
    }

    __disable_irq();
    capture_done   = 0U;
    uint32_t sum   = capture_sum;
    uint16_t peak  = capture_peak;
    uint16_t count = capture_count;
    __enable_irq();

    adc_result      = (uint16_t)(sum / count);
    voltage         = ((float)adc_result / ADC_MAX) * VREF;
    current_mA      = voltage / R_SHUNT;

    float peak_v    = ((float)peak / ADC_MAX) * VREF;
    current_peak_mA = peak_v / R_SHUNT;
    adc_last_tick   = HAL_GetTick();
}

static void UpdateModbusRegisters(void)
{
    uint32_t signal_age   = HAL_GetTick() - adc_last_tick;
    uint8_t  signal_valid = (signal_age <= SIGNAL_TIMEOUT_MS) ? 1U : 0U;

    if (!signal_valid)
    {
        adc_result = 0U;
        current_mA = 0.0f;
    }

    modbus_regs[0] = (uint16_t)(voltage         * 100.0f);
    modbus_regs[1] = (uint16_t)(current_mA      * 100.0f);
    modbus_regs[2] = (uint16_t)(current_peak_mA * 100.0f);
    modbus_regs[3] = signal_valid;
    modbus_regs[4] = ((current_mA > OVERCURRENT_LIMIT_MA)||(pulse_width_us > ALARM_PULSE_WIDTH_US)) ? 1U : 0U;
}

static void UpdateAlarmOutput(void)
{
    if (comp_overcurrent || (pulse_width_us > ALARM_PULSE_WIDTH_US))
    {
        HAL_GPIO_WritePin(ALARM_GPIO_PORT, ALARM_GPIO_PIN, GPIO_PIN_SET);
    }
    else
    {
        HAL_GPIO_WritePin(ALARM_GPIO_PORT, ALARM_GPIO_PIN, GPIO_PIN_RESET);
    }
}

static void Modbus_ResetRxState(void)
{
    __disable_irq();
    modbus_rx_ready = 0U;
    modbus_rx_len   = 0U;
    __enable_irq();
}

/* Запустить неблокирующую передачу, если передатчик свободен */
static void Modbus_SendResponse(uint8_t len)
{
    if (modbus_tx_busy)
    {
        /* Предыдущий ответ ещё не ушёл — игнорируем (мастер сам повторит запрос) */
        return;
    }

    modbus_tx_len = len;
    modbus_tx_busy = 1U;
    HAL_GPIO_WritePin(LED_GPIO_Port, LED_Pin, GPIO_PIN_RESET);
    HAL_UART_Transmit_IT(&huart2, modbus_tx_buf, len);
}

void HAL_UART_TxCpltCallback(UART_HandleTypeDef *huart)
{
    if (huart->Instance != USART2)
    {
        return;
    }

    modbus_tx_busy = 0U;
    HAL_GPIO_WritePin(LED_GPIO_Port, LED_Pin, GPIO_PIN_SET);
}

void HAL_TIM_IC_CaptureCallback(TIM_HandleTypeDef *htim)
{
    if (htim->Instance != TIM2)
    {
        return;
    }

    if (htim->Channel == HAL_TIM_ACTIVE_CHANNEL_1)
    {
        StopAdcCaptureAndFinalize();
        return;
    }

    if (htim->Channel == HAL_TIM_ACTIVE_CHANNEL_2)
    {
        uint32_t period   = HAL_TIM_ReadCapturedValue(htim, TIM_CHANNEL_2);
        uint32_t width    = HAL_TIM_ReadCapturedValue(htim, TIM_CHANNEL_1);
        uint16_t width_us = (uint16_t)width;

        pulse_width_us_raw = width_us;

        if (!IsPulseValid(period, width, width_us))
        {
            return;
        }

        pulse_period_ticks = period;
        pulse_width_ticks  = width;
        pulse_width_us     = width_us;
        pulse_width_prev   = width_us;
        pulse_period_prev  = period;
        adc_last_tick      = HAL_GetTick();

        StartAdcCapture();
    }
}

void HAL_ADC_ConvHalfCpltCallback(ADC_HandleTypeDef *hadc)
{
    if (hadc->Instance == ADC1)
    {
        adc_half_ready = 1U;
    }
}

void HAL_ADC_ConvCpltCallback(ADC_HandleTypeDef *hadc)
{
    if (hadc->Instance == ADC1)
    {
        adc_full_ready = 1U;
    }
}

void HAL_UART_RxCpltCallback(UART_HandleTypeDef *huart)
{
    if (huart->Instance != USART2)
    {
        return;
    }

    if (modbus_rx_len < MODBUS_RX_BUF_LEN)
    {
        modbus_rx_buf[modbus_rx_len++] = uart_rx_byte;
    }

    modbus_last_byte_tick = HAL_GetTick();
    HAL_UART_Receive_IT(&huart2, &uart_rx_byte, 1U);
    HAL_GPIO_TogglePin(LED_GPIO_Port, LED_Pin);
}
/* USER CODE END 0 */

int main(void)
{
    HAL_Init();
    SystemClock_Config();

    MX_GPIO_Init();
    MX_DMA_Init();
    MX_ADC1_Init();
    MX_DAC1_Init();

    __HAL_RCC_TIM2_CLK_ENABLE();
    MX_TIM2_Init();

    MX_USART2_UART_Init();
    MX_COMP1_Init();

    /* USER CODE BEGIN 2 */
    HAL_ADCEx_Calibration_Start(&hadc1, ADC_SINGLE_ENDED);
    HAL_ADC_Start_DMA(&hadc1, (uint32_t *)adc_buffer, ADC_BUF_LEN);

    HAL_DAC_Start(&hdac1, DAC_CHANNEL_1);
    HAL_DAC_SetValue(&hdac1, DAC_CHANNEL_1, DAC_ALIGN_12B_R, DAC_OVERCURRENT_CODE);

    HAL_COMP_Start(&hcomp1);

    HAL_UART_Receive_IT(&huart2, &uart_rx_byte, 1U);
    HAL_TIM_IC_Start_IT(&htim2, TIM_CHANNEL_1);
    HAL_TIM_IC_Start_IT(&htim2, TIM_CHANNEL_2);
    /* USER CODE END 2 */

    while (1)
    {
        comp_overcurrent = (HAL_COMP_GetOutputLevel(&hcomp1) == COMP_OUTPUT_LEVEL_HIGH) ? 1U : 0U;

        UpdateMeasuredValues();

        if (adc_half_ready)
        {
            __disable_irq();
            adc_half_ready = 0U;
            __enable_irq();
            Process_Block((const uint16_t *)&adc_buffer[0], ADC_BUF_LEN / 2U);
        }

        if (adc_full_ready)
        {
            __disable_irq();
            adc_full_ready = 0U;
            __enable_irq();
            Process_Block((const uint16_t *)&adc_buffer[ADC_BUF_LEN / 2U], ADC_BUF_LEN / 2U);
        }

        UpdateModbusRegisters();
        UpdateAlarmOutput();

        if ((modbus_rx_len > 0U) &&
            (!modbus_rx_ready) &&
            (!modbus_tx_busy) &&   /* не начинаем парсинг, пока предыдущий ответ не ушёл */
            ((HAL_GetTick() - modbus_last_byte_tick) >= MODBUS_FRAME_GAP_MS))
        {
            modbus_rx_ready = 1U;
        }

        if (modbus_rx_ready)
        {
            Modbus_Process();
            Modbus_ResetRxState();
        }
    }
}

/* USER CODE BEGIN 4 */
static uint16_t Modbus_CRC16(const uint8_t *buf, uint8_t len)
{
    uint16_t crc = 0xFFFFU;

    for (uint8_t pos = 0U; pos < len; pos++)
    {
        crc ^= buf[pos];

        for (uint8_t i = 0U; i < 8U; i++)
        {
            crc = (crc & 0x0001U) ? (uint16_t)((crc >> 1U) ^ 0xA001U) : (uint16_t)(crc >> 1U);
        }
    }

    return crc;
}

static void Modbus_SendException(uint8_t slave, uint8_t func, uint8_t ex_code)
{
    uint8_t resp_len = 0U;

    modbus_tx_buf[resp_len++] = slave;
    modbus_tx_buf[resp_len++] = (uint8_t)(func | 0x80U);
    modbus_tx_buf[resp_len++] = ex_code;

    uint16_t crc = Modbus_CRC16(modbus_tx_buf, resp_len);
    modbus_tx_buf[resp_len++] = (uint8_t)(crc & 0x00FFU);
    modbus_tx_buf[resp_len++] = (uint8_t)(crc >> 8U);

    Modbus_SendResponse(resp_len);
}

static void Modbus_Process(void)
{
    if (modbus_rx_len < 8U)
    {
        modbus_regs[0] = 100;
        return;
    }

    uint16_t rx_crc_calc = Modbus_CRC16(modbus_rx_buf, (uint8_t)(modbus_rx_len - 2U));
    uint16_t rx_crc_recv = (uint16_t)modbus_rx_buf[modbus_rx_len - 2U] |
                           ((uint16_t)modbus_rx_buf[modbus_rx_len - 1U] << 8U);

    if (rx_crc_calc != rx_crc_recv)
    {
        /* Молча игнорируем — стандарт Modbus RTU */
        return;
    }

    uint8_t  slave = modbus_rx_buf[0];
    uint8_t  func  = modbus_rx_buf[1];
    uint16_t start = ((uint16_t)modbus_rx_buf[2] << 8U) | modbus_rx_buf[3];
    uint16_t qty   = ((uint16_t)modbus_rx_buf[4] << 8U) | modbus_rx_buf[5];

    if (slave != MODBUS_SLAVE_ADDR)
    {
        return;
    }

    if (func != MODBUS_FUNC_READ_HOLDING)
    {
        Modbus_SendException(slave, func, MODBUS_EX_ILLEGAL_FUNC);
        return;
    }

    if ((qty == 0U) || (qty > 125U))
    {
        Modbus_SendException(slave, func, MODBUS_EX_ILLEGAL_VALUE);
        return;
    }

    if ((start >= MODBUS_MAX_REGS) || ((start + qty) > MODBUS_MAX_REGS))
    {
        Modbus_SendException(slave, func, MODBUS_EX_ILLEGAL_ADDR);
        return;
    }

    uint8_t byte_count = (uint8_t)(qty * 2U);
    uint8_t resp_len   = 0U;

    if ((uint16_t)(3U + byte_count + 2U) > MODBUS_TX_BUF_LEN)
    {
        Modbus_SendException(slave, func, MODBUS_EX_ILLEGAL_VALUE);
        return;
    }

    modbus_tx_buf[resp_len++] = slave;
    modbus_tx_buf[resp_len++] = func;
    modbus_tx_buf[resp_len++] = byte_count;

    for (uint16_t i = 0U; i < qty; i++)
    {
        uint16_t v = modbus_regs[start + i];
        modbus_tx_buf[resp_len++] = (uint8_t)(v >> 8U);
        modbus_tx_buf[resp_len++] = (uint8_t)(v & 0x00FFU);
    }

    uint16_t crc = Modbus_CRC16(modbus_tx_buf, resp_len);
    modbus_tx_buf[resp_len++] = (uint8_t)(crc & 0x00FFU);
    modbus_tx_buf[resp_len++] = (uint8_t)(crc >> 8U);

    Modbus_SendResponse(resp_len);
}
/* USER CODE END 4 */

void SystemClock_Config(void)
{
    RCC_OscInitTypeDef RCC_OscInitStruct = {0};
    RCC_ClkInitTypeDef RCC_ClkInitStruct = {0};

    HAL_PWREx_ControlVoltageScaling(PWR_REGULATOR_VOLTAGE_SCALE1);

    RCC_OscInitStruct.OscillatorType      = RCC_OSCILLATORTYPE_HSI;
    RCC_OscInitStruct.HSIState            = RCC_HSI_ON;
    RCC_OscInitStruct.HSICalibrationValue = RCC_HSICALIBRATION_DEFAULT;
    RCC_OscInitStruct.PLL.PLLState        = RCC_PLL_NONE;
    if (HAL_RCC_OscConfig(&RCC_OscInitStruct) != HAL_OK) Error_Handler();

    RCC_ClkInitStruct.ClockType      = RCC_CLOCKTYPE_HCLK | RCC_CLOCKTYPE_SYSCLK
                                     | RCC_CLOCKTYPE_PCLK1 | RCC_CLOCKTYPE_PCLK2;
    RCC_ClkInitStruct.SYSCLKSource   = RCC_SYSCLKSOURCE_HSI;
    RCC_ClkInitStruct.AHBCLKDivider  = RCC_SYSCLK_DIV1;
    RCC_ClkInitStruct.APB1CLKDivider = RCC_HCLK_DIV1;
    RCC_ClkInitStruct.APB2CLKDivider = RCC_HCLK_DIV1;
    if (HAL_RCC_ClockConfig(&RCC_ClkInitStruct, FLASH_LATENCY_0) != HAL_OK) Error_Handler();
}

static void MX_ADC1_Init(void)
{
    ADC_MultiModeTypeDef   multimode = {0};
    ADC_ChannelConfTypeDef sConfig   = {0};

    hadc1.Instance                   = ADC1;
    hadc1.Init.ClockPrescaler        = ADC_CLOCK_SYNC_PCLK_DIV2;
    hadc1.Init.Resolution            = ADC_RESOLUTION_12B;
    hadc1.Init.DataAlign             = ADC_DATAALIGN_RIGHT;
    hadc1.Init.GainCompensation      = 0;
    hadc1.Init.ScanConvMode          = ADC_SCAN_DISABLE;
    hadc1.Init.EOCSelection          = ADC_EOC_SINGLE_CONV;
    hadc1.Init.LowPowerAutoWait      = DISABLE;
    hadc1.Init.ContinuousConvMode    = ENABLE;
    hadc1.Init.NbrOfConversion       = 1;
    hadc1.Init.DiscontinuousConvMode = DISABLE;
    hadc1.Init.ExternalTrigConv      = ADC_SOFTWARE_START;
    hadc1.Init.ExternalTrigConvEdge  = ADC_EXTERNALTRIGCONVEDGE_NONE;
    hadc1.Init.DMAContinuousRequests = ENABLE;
    hadc1.Init.Overrun               = ADC_OVR_DATA_PRESERVED;
    hadc1.Init.OversamplingMode      = DISABLE;
    if (HAL_ADC_Init(&hadc1) != HAL_OK) Error_Handler();

    multimode.Mode = ADC_MODE_INDEPENDENT;
    if (HAL_ADCEx_MultiModeConfigChannel(&hadc1, &multimode) != HAL_OK) Error_Handler();

    sConfig.Channel      = ADC_CHANNEL_1;
    sConfig.Rank         = ADC_REGULAR_RANK_1;
    sConfig.SamplingTime = ADC_SAMPLETIME_2CYCLES_5;
    sConfig.SingleDiff   = ADC_SINGLE_ENDED;
    sConfig.OffsetNumber = ADC_OFFSET_NONE;
    sConfig.Offset       = 0;
    if (HAL_ADC_ConfigChannel(&hadc1, &sConfig) != HAL_OK) Error_Handler();
}

static void MX_COMP1_Init(void)
{
    hcomp1.Instance            = COMP1;
    hcomp1.Init.InputPlus      = COMP_INPUT_PLUS_IO2;
    hcomp1.Init.InputMinus     = COMP_INPUT_MINUS_DAC1_CH1;
    hcomp1.Init.OutputPol      = COMP_OUTPUTPOL_NONINVERTED;
    hcomp1.Init.Hysteresis     = COMP_HYSTERESIS_NONE;
    hcomp1.Init.BlankingSrce   = COMP_BLANKINGSRC_NONE;
    hcomp1.Init.TriggerMode    = COMP_TRIGGERMODE_NONE;
    if (HAL_COMP_Init(&hcomp1) != HAL_OK) Error_Handler();
}

static void MX_DAC1_Init(void)
{
    DAC_ChannelConfTypeDef sConfig = {0};

    hdac1.Instance = DAC1;
    if (HAL_DAC_Init(&hdac1) != HAL_OK) Error_Handler();

    sConfig.DAC_HighFrequency           = DAC_HIGH_FREQUENCY_INTERFACE_MODE_AUTOMATIC;
    sConfig.DAC_DMADoubleDataMode       = DISABLE;
    sConfig.DAC_SignedFormat            = DISABLE;
    sConfig.DAC_SampleAndHold           = DAC_SAMPLEANDHOLD_DISABLE;
    sConfig.DAC_Trigger                 = DAC_TRIGGER_NONE;
    sConfig.DAC_Trigger2                = DAC_TRIGGER_NONE;
    sConfig.DAC_OutputBuffer            = DAC_OUTPUTBUFFER_DISABLE;
    sConfig.DAC_ConnectOnChipPeripheral = DAC_CHIPCONNECT_INTERNAL;
    sConfig.DAC_UserTrimming            = DAC_TRIMMING_FACTORY;
    if (HAL_DAC_ConfigChannel(&hdac1, &sConfig, DAC_CHANNEL_1) != HAL_OK) Error_Handler();
}

static void MX_TIM2_Init(void)
{
    TIM_ClockConfigTypeDef  sClockSourceConfig = {0};
    TIM_SlaveConfigTypeDef  sSlaveConfig       = {0};
    TIM_MasterConfigTypeDef sMasterConfig      = {0};
    TIM_IC_InitTypeDef      sConfigIC          = {0};

    htim2.Instance               = TIM2;
    htim2.Init.Prescaler         = 15;
    htim2.Init.CounterMode       = TIM_COUNTERMODE_UP;
    htim2.Init.Period            = 0xFFFFFFFF;
    htim2.Init.ClockDivision     = TIM_CLOCKDIVISION_DIV1;
    htim2.Init.AutoReloadPreload = TIM_AUTORELOAD_PRELOAD_DISABLE;
    if (HAL_TIM_IC_Init(&htim2) != HAL_OK) Error_Handler();

    sClockSourceConfig.ClockSource = TIM_CLOCKSOURCE_INTERNAL;
    if (HAL_TIM_ConfigClockSource(&htim2, &sClockSourceConfig) != HAL_OK) Error_Handler();

    sConfigIC.ICPolarity  = TIM_INPUTCHANNELPOLARITY_RISING;
    sConfigIC.ICSelection = TIM_ICSELECTION_DIRECTTI;
    sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
    sConfigIC.ICFilter    = 8;
    if (HAL_TIM_IC_ConfigChannel(&htim2, &sConfigIC, TIM_CHANNEL_2) != HAL_OK) Error_Handler();

    sConfigIC.ICPolarity  = TIM_INPUTCHANNELPOLARITY_FALLING;
    sConfigIC.ICSelection = TIM_ICSELECTION_INDIRECTTI;
    sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
    sConfigIC.ICFilter    = 8;
    if (HAL_TIM_IC_ConfigChannel(&htim2, &sConfigIC, TIM_CHANNEL_1) != HAL_OK) Error_Handler();

    sSlaveConfig.SlaveMode        = TIM_SLAVEMODE_RESET;
    sSlaveConfig.InputTrigger     = TIM_TS_TI2FP2;
    sSlaveConfig.TriggerPolarity  = TIM_TRIGGERPOLARITY_RISING;
    sSlaveConfig.TriggerPrescaler = TIM_ICPSC_DIV1;
    sSlaveConfig.TriggerFilter    = 0;
    if (HAL_TIM_SlaveConfigSynchro(&htim2, &sSlaveConfig) != HAL_OK) Error_Handler();

    sMasterConfig.MasterOutputTrigger = TIM_TRGO_RESET;
    sMasterConfig.MasterSlaveMode     = TIM_MASTERSLAVEMODE_DISABLE;
    if (HAL_TIMEx_MasterConfigSynchronization(&htim2, &sMasterConfig) != HAL_OK) Error_Handler();

    HAL_NVIC_SetPriority(TIM2_IRQn, 0, 0);
    HAL_NVIC_EnableIRQ(TIM2_IRQn);
}

static void MX_USART2_UART_Init(void)
{
    huart2.Instance                    = USART2;
    huart2.Init.BaudRate               = 9600;
    huart2.Init.WordLength             = UART_WORDLENGTH_8B;
    huart2.Init.StopBits               = UART_STOPBITS_1;
    huart2.Init.Parity                 = UART_PARITY_NONE;
    huart2.Init.Mode                   = UART_MODE_TX_RX;
    huart2.Init.HwFlowCtl              = UART_HWCONTROL_NONE;
    huart2.Init.OverSampling           = UART_OVERSAMPLING_16;
    huart2.Init.OneBitSampling         = UART_ONE_BIT_SAMPLE_DISABLE;
    huart2.Init.ClockPrescaler         = UART_PRESCALER_DIV1;
    huart2.AdvancedInit.AdvFeatureInit = UART_ADVFEATURE_NO_INIT;
    if (HAL_UART_Init(&huart2) != HAL_OK) Error_Handler();
    if (HAL_UARTEx_SetTxFifoThreshold(&huart2, UART_TXFIFO_THRESHOLD_1_8) != HAL_OK) Error_Handler();
    if (HAL_UARTEx_SetRxFifoThreshold(&huart2, UART_RXFIFO_THRESHOLD_1_8) != HAL_OK) Error_Handler();
    if (HAL_UARTEx_DisableFifoMode(&huart2) != HAL_OK) Error_Handler();

    HAL_NVIC_SetPriority(USART2_IRQn, 1, 0);
    HAL_NVIC_EnableIRQ(USART2_IRQn);
}

static void MX_DMA_Init(void)
{
    __HAL_RCC_DMAMUX1_CLK_ENABLE();
    __HAL_RCC_DMA1_CLK_ENABLE();

    HAL_NVIC_SetPriority(DMA1_Channel1_IRQn, 1, 0);
    HAL_NVIC_EnableIRQ(DMA1_Channel1_IRQn);
}

static void MX_GPIO_Init(void)
{
    GPIO_InitTypeDef GPIO_InitStruct = {0};

    __HAL_RCC_GPIOA_CLK_ENABLE();
    __HAL_RCC_GPIOB_CLK_ENABLE();
    __HAL_RCC_GPIOC_CLK_ENABLE();

    HAL_GPIO_WritePin(ALARM_GPIO_Port, ALARM_Pin, GPIO_PIN_RESET);
    HAL_GPIO_WritePin(LED_GPIO_Port, LED_Pin, GPIO_PIN_RESET);

    GPIO_InitStruct.Pin  = GPIO_PIN_0;
    GPIO_InitStruct.Mode = GPIO_MODE_ANALOG;
    GPIO_InitStruct.Pull = GPIO_NOPULL;
    HAL_GPIO_Init(GPIOA, &GPIO_InitStruct);

    GPIO_InitStruct.Pin       = GPIO_PIN_1;
    GPIO_InitStruct.Mode      = GPIO_MODE_AF_PP;
    GPIO_InitStruct.Pull      = GPIO_PULLDOWN;
    GPIO_InitStruct.Speed     = GPIO_SPEED_FREQ_HIGH;
    GPIO_InitStruct.Alternate = GPIO_AF1_TIM2;
    HAL_GPIO_Init(GPIOA, &GPIO_InitStruct);

    GPIO_InitStruct.Pin       = GPIO_PIN_2;
    GPIO_InitStruct.Mode      = GPIO_MODE_AF_PP;
    GPIO_InitStruct.Pull      = GPIO_NOPULL;
    GPIO_InitStruct.Speed     = GPIO_SPEED_FREQ_HIGH;
    GPIO_InitStruct.Alternate = GPIO_AF7_USART2;
    HAL_GPIO_Init(GPIOA, &GPIO_InitStruct);

    /* PA3 — USART2_RX (AF7).
       ВНИМАНИЕ: COMP1 IO2 тоже на PA3. Убедись, что COMP использует
       другой входной пин или переключи RX на PA15 (AF7 USART2). */
    GPIO_InitStruct.Pin       = GPIO_PIN_3;
    GPIO_InitStruct.Mode      = GPIO_MODE_AF_PP;
    GPIO_InitStruct.Pull      = GPIO_PULLUP;
    GPIO_InitStruct.Speed     = GPIO_SPEED_FREQ_HIGH;
    GPIO_InitStruct.Alternate = GPIO_AF7_USART2;
    HAL_GPIO_Init(GPIOA, &GPIO_InitStruct);

    GPIO_InitStruct.Pin   = ALARM_Pin;
    GPIO_InitStruct.Mode  = GPIO_MODE_OUTPUT_PP;
    GPIO_InitStruct.Pull  = GPIO_NOPULL;
    GPIO_InitStruct.Speed = GPIO_SPEED_FREQ_LOW;
    HAL_GPIO_Init(ALARM_GPIO_Port, &GPIO_InitStruct);

    GPIO_InitStruct.Pin   = LED_Pin;
    GPIO_InitStruct.Mode  = GPIO_MODE_OUTPUT_PP;
    GPIO_InitStruct.Pull  = GPIO_NOPULL;
    GPIO_InitStruct.Speed = GPIO_SPEED_FREQ_LOW;
    HAL_GPIO_Init(LED_GPIO_Port, &GPIO_InitStruct);
}

void Error_Handler(void)
{
    __disable_irq();
    while (1) {}
}

#ifdef USE_FULL_ASSERT
void assert_failed(uint8_t *file, uint32_t line)
{
    (void)file;
    (void)line;
}
#endif
