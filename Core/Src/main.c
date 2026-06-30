/* USER CODE BEGIN Header */

/* USER CODE END Header */

#include "main.h"
#include <string.h>

/* USER CODE BEGIN Includes */
/* USER CODE END Includes */

/* USER CODE BEGIN PD */
#define NUM_CHANNELS             4U

#define ADC_BUF_LEN              512U
#define ADC_CH_BUF_LEN    (ADC_BUF_LEN / 2U)

static volatile uint16_t adc1_buf[ADC_BUF_LEN];
static volatile uint16_t adc2_buf[ADC_BUF_LEN];

static uint16_t ch1_buf[ADC_CH_BUF_LEN];  // ADC1 CH3  (PA2)
static uint16_t ch2_buf[ADC_CH_BUF_LEN];  // ADC1 CH14 (PB11)
static uint16_t ch3_buf[ADC_CH_BUF_LEN];  // ADC2 CH3  (PA6)
static uint16_t ch4_buf[ADC_CH_BUF_LEN];  // ADC2 CH4  (PA7)

#define VREF                     3.3f
#define R_SHUNT                  0.95f
#define ADC_MAX                  4095.0f
#define SIGNAL_TIMEOUT_MS        1000U

#define MODBUS_SLAVE_ADDR        0x01U
#define MODBUS_FUNC_READ_HOLDING 0x03U
#define MODBUS_REGS_PER_CH       5U
#define MODBUS_MAX_REGS          (NUM_CHANNELS * MODBUS_REGS_PER_CH)   /* 20 */
#define MODBUS_RX_BUF_LEN        64U
#define MODBUS_TX_BUF_LEN        128U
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
ADC_HandleTypeDef hadc2;
DMA_HandleTypeDef hdma_adc1;
DMA_HandleTypeDef hdma_adc2;

COMP_HandleTypeDef hcomp1;
COMP_HandleTypeDef hcomp2;
COMP_HandleTypeDef hcomp3;
COMP_HandleTypeDef hcomp4;

DAC_HandleTypeDef hdac1;
DAC_HandleTypeDef hdac3;

TIM_HandleTypeDef htim2;
TIM_HandleTypeDef htim3;
TIM_HandleTypeDef htim4;
TIM_HandleTypeDef htim8;

UART_HandleTypeDef huart2;

/* USER CODE BEGIN PV */


typedef struct
{

    volatile uint8_t  capture_active;
    volatile uint8_t  capture_done;
    volatile uint32_t capture_sum;
    volatile uint16_t capture_peak;
    volatile uint32_t capture_count;


    volatile uint16_t adc_result;
    volatile float    voltage;
    volatile float    current_mA;
    volatile float    current_peak_mA;
    volatile uint32_t adc_last_tick;


    volatile uint32_t pulse_width_ticks;
    volatile uint32_t pulse_period_ticks;
    volatile uint16_t pulse_width_us;
    volatile uint16_t pulse_width_us_raw;
    volatile uint32_t pulse_period_prev;
    volatile uint16_t pulse_width_prev;
    volatile uint16_t capture_start_pos;


    volatile uint8_t  comp_overcurrent;
} Channel_t;

static Channel_t ch[NUM_CHANNELS];

static volatile uint8_t adc1_half_ready = 0U;
static volatile uint8_t adc1_full_ready = 0U;
static volatile uint8_t adc2_half_ready = 0U;
static volatile uint8_t adc2_full_ready = 0U;

static volatile uint16_t adc_buffer[ADC_BUF_LEN];

/* ДЛЯ отладки таймеров */
static uint32_t dbg_fall_tick = 0;
static uint32_t dbg_rise_tick = 0;

/* Modbus */
static volatile uint32_t modbus_last_byte_tick = 0U;
static volatile uint8_t  modbus_rx_len         = 0U;
static volatile uint8_t  modbus_rx_ready       = 0U;
static volatile uint8_t  modbus_tx_busy        = 0U;

static uint16_t modbus_regs[MODBUS_MAX_REGS];
static uint8_t  modbus_rx_buf[MODBUS_RX_BUF_LEN];
static uint8_t  modbus_tx_buf[MODBUS_TX_BUF_LEN];
static uint8_t  uart_rx_byte                   = 0U;
/* USER CODE END PV */

/* Private function prototypes -----------------------------------------------*/
void SystemClock_Config(void);
static void MX_GPIO_Init(void);
static void MX_DMA_Init(void);
static void MX_ADC1_Init(void);
static void MX_ADC2_Init(void);
static void MX_TIM2_Init(void);
static void MX_TIM3_Init(void);
static void MX_TIM4_Init(void);
static void MX_TIM8_Init(void);
static void MX_USART2_UART_Init(void);
static void MX_COMP1_Init(void);
static void MX_COMP2_Init(void);
static void MX_COMP3_Init(void);
static void MX_COMP4_Init(void);
static void MX_DAC1_Init(void);
static void MX_DAC3_Init(void);

/* USER CODE BEGIN PFP */
static uint16_t Modbus_CRC16(const uint8_t *buf, uint8_t len);
static void     Modbus_Process(void);
static void     Modbus_SendResponse(uint8_t len);
static void     Modbus_SendException(uint8_t slave, uint8_t func, uint8_t ex_code);
static void     Modbus_ResetRxState(void);

static uint8_t  IsPulseValid(uint8_t idx, uint32_t period, uint32_t width, uint16_t width_us);
static void 	StartAdcCapture(uint8_t idx);
static void 	StopAdcCapture(uint8_t idx);
static void 	Process_Block(uint8_t idx, const uint16_t *buf, uint16_t len);
static void     UpdateMeasuredValues(uint8_t idx);
static void     UpdateModbusRegisters(void);
static void     UpdateAlarmOutput(void);
/* USER CODE END PFP */

/* USER CODE BEGIN 0 */



static uint8_t IsPulseValid(uint8_t idx, uint32_t period, uint32_t width, uint16_t width_us)
{
    if ((period == 0U) || (width == 0U) || (width > period)) return 0U;
    if (width_us < PULSE_MIN_US) return 0U;

    if ((ch[idx].pulse_width_prev != 0U) && (ch[idx].pulse_period_prev != 0U))
    {
        uint32_t p_min = (ch[idx].pulse_period_prev < period) ? ch[idx].pulse_period_prev : period;
        uint32_t p_max = (ch[idx].pulse_period_prev > period) ? ch[idx].pulse_period_prev : period;

        if (p_max <= (PERIOD_JUMP_FACTOR * p_min))
        {
            uint16_t w_min = (ch[idx].pulse_width_prev < width_us) ? ch[idx].pulse_width_prev : width_us;
            uint16_t w_max = (ch[idx].pulse_width_prev > width_us) ? ch[idx].pulse_width_prev : width_us;
            if ((w_min > 0U) && (w_max >= (uint32_t)(PULSE_JUMP_FACTOR * w_min))) return 0U;
        }
    }
    return 1U;
}

static void Deinterleave(const volatile uint16_t *src, uint16_t *ch_a, uint16_t *ch_b, uint16_t src_len)
{
    for (uint16_t i = 0U; i < src_len; i += 2U)
    {
        ch_a[i / 2U] = src[i];
        ch_b[i / 2U] = src[i + 1U];
    }
}

static void StartAdcCapture(uint8_t idx)
{
    ch[idx].capture_sum   = 0U;
    ch[idx].capture_peak  = 0U;
    ch[idx].capture_count = 0U;
    ch[idx].capture_done  = 0U;
    ch[idx].capture_active = 1U;

    if (idx == 0U || idx == 1U)
    {
        HAL_ADC_Stop_DMA(&hadc1);  // на случай если предыдущий не завершился
        HAL_ADC_Start_DMA(&hadc1, (uint32_t*)adc1_buf, ADC_BUF_LEN);
    }
    else
    {
        HAL_ADC_Stop_DMA(&hadc2);
        HAL_ADC_Start_DMA(&hadc2, (uint32_t*)adc2_buf, ADC_BUF_LEN);
    }
}

static void StopAdcCapture(uint8_t idx)
{
    if (!ch[idx].capture_active) return;
    ch[idx].capture_active = 0U;

    uint16_t captured;

    if (idx == 0U || idx == 1U)
    {
        // Сначала читаем счётчик — ДО остановки
        captured = (uint16_t)(ADC_BUF_LEN - __HAL_DMA_GET_COUNTER(hadc1.DMA_Handle));
        HAL_ADC_Stop_DMA(&hadc1);

        if (captured < 2U) return;

        // Deinterleave
        uint16_t half = captured / 2U;
        for (uint16_t i = 0U, j = 0U; i < (half * 2U); i += 2U, j++)
        {
            ch1_buf[j] = adc1_buf[i];
            ch2_buf[j] = adc1_buf[i + 1U];
        }

        // Process
        for (uint16_t j = 0U; j < half; j++)
        {
            ch[0].capture_sum += ch1_buf[j];
            ch[1].capture_sum += ch2_buf[j];
            if (ch1_buf[j] > ch[0].capture_peak) ch[0].capture_peak = ch1_buf[j];
            if (ch2_buf[j] > ch[1].capture_peak) ch[1].capture_peak = ch2_buf[j];
        }
        ch[0].capture_count = half;
        ch[1].capture_count = half;
        ch[0].capture_done  = 1U;
        ch[1].capture_done  = 1U;
    }
    else
    {
        captured = (uint16_t)(ADC_BUF_LEN - __HAL_DMA_GET_COUNTER(hadc2.DMA_Handle));
        HAL_ADC_Stop_DMA(&hadc2);

        if (captured < 2U) return;

        uint16_t half = captured / 2U;
        for (uint16_t i = 0U, j = 0U; i < (half * 2U); i += 2U, j++)
        {
            ch3_buf[j] = adc2_buf[i];
            ch4_buf[j] = adc2_buf[i + 1U];
        }

        for (uint16_t j = 0U; j < half; j++)
        {
            ch[2].capture_sum += ch3_buf[j];
            ch[3].capture_sum += ch4_buf[j];
            if (ch3_buf[j] > ch[2].capture_peak) ch[2].capture_peak = ch3_buf[j];
            if (ch4_buf[j] > ch[3].capture_peak) ch[3].capture_peak = ch4_buf[j];
        }
        ch[2].capture_count = half;
        ch[3].capture_count = half;
        ch[2].capture_done  = 1U;
        ch[3].capture_done  = 1U;
    }
}

static void Process_Block(uint8_t idx, const uint16_t *buf, uint16_t len)
{
    if (!ch[idx].capture_active) return;

    for (uint16_t i = 0U; i < len; i++)
    {
        // Ограничиваем накопление: 4095 × 65535 = ~268M < uint32_t max (4294M)
        // значит 1000 сэмплов × 4095 = 4M — безопасно
        // Просто ограничим count чтобы не переполнить sum:
        if (ch[idx].capture_count >= 10000U) break;  // максимум 10к сэмплов на импульс

        ch[idx].capture_sum += buf[i];
        if (buf[i] > ch[idx].capture_peak) ch[idx].capture_peak = buf[i];
        ch[idx].capture_count++;
    }
}

static void UpdateMeasuredValues(uint8_t idx)
{
    if (!(ch[idx].capture_done && (ch[idx].capture_count > 0U))) return;

    __disable_irq();
    ch[idx].capture_done   = 0U;
    uint32_t sum           = ch[idx].capture_sum;
    uint16_t peak          = ch[idx].capture_peak;
    uint32_t count         = ch[idx].capture_count;
    ch[idx].capture_sum    = 0U;
    ch[idx].capture_count  = 0U;
    ch[idx].capture_peak   = 0U;
    __enable_irq();

    ch[idx].adc_result      = (uint16_t)(sum / count);
    ch[idx].voltage         = ((float)ch[idx].adc_result / ADC_MAX) * VREF;
    ch[idx].current_mA      = ch[idx].voltage / R_SHUNT;
    float peak_v            = ((float)peak / ADC_MAX) * VREF;
    ch[idx].current_peak_mA = peak_v / R_SHUNT;
    ch[idx].adc_last_tick   = HAL_GetTick();
}


static void UpdateModbusRegisters(void)
{
    for (uint8_t i = 0U; i < NUM_CHANNELS; i++)
    {
        uint32_t signal_age   = HAL_GetTick() - ch[i].adc_last_tick;
        uint8_t  signal_valid = (signal_age <= SIGNAL_TIMEOUT_MS) ? 1U : 0U;

        if (!signal_valid)
        {
            ch[i].adc_result  = 0U;
            ch[i].current_mA  = 0.0f;
        }

        uint16_t base = (uint16_t)(i * MODBUS_REGS_PER_CH);
        modbus_regs[base + 0U] = (uint16_t)(ch[i].voltage         * 100.0f);
        modbus_regs[base + 1U] = (uint16_t)(ch[i].current_mA      * 100.0f);
        modbus_regs[base + 2U] = (uint16_t)(ch[i].current_peak_mA * 100.0f);
        modbus_regs[base + 3U] = signal_valid;
        modbus_regs[base + 4U] = ((ch[i].current_mA > OVERCURRENT_LIMIT_MA) ||
                                   (ch[i].pulse_width_us > ALARM_PULSE_WIDTH_US)) ? 1U : 0U;
    }
}

/* --- РћР±С‰РёР№ ALARM: Р»СЋР±РѕР№ РєР°РЅР°Р» РІ С‚СЂРµРІРѕРіРµ --- */
static void UpdateAlarmOutput(void)
{
    uint8_t alarm = 0U;
    for (uint8_t i = 0U; i < NUM_CHANNELS; i++)
    {
        if (ch[i].comp_overcurrent || (ch[i].pulse_width_us > ALARM_PULSE_WIDTH_US))
        {
            alarm = 1U;
            break;
        }
    }
    HAL_GPIO_WritePin(ALARM_GPIO_PORT, ALARM_GPIO_PIN,
                      alarm ? GPIO_PIN_SET : GPIO_PIN_RESET);
}

/* ---------- Callbacks ---------- */

void HAL_UART_TxCpltCallback(UART_HandleTypeDef *huart)
{
    if (huart->Instance != USART2) return;
    modbus_tx_busy = 0U;
    HAL_GPIO_WritePin(LED_GPIO_Port, LED_Pin, GPIO_PIN_SET);
}

void HAL_ADC_ConvHalfCpltCallback(ADC_HandleTypeDef *hadc)
{
    if (hadc->Instance == ADC1)
    {
        Deinterleave(&adc1_buf[0], ch1_buf, ch2_buf, ADC_BUF_LEN / 2U);
        Process_Block(0, ch1_buf, ADC_CH_BUF_LEN / 2U);
        Process_Block(1, ch2_buf, ADC_CH_BUF_LEN / 2U);
    }
    else if (hadc->Instance == ADC2)
    {
        Deinterleave(&adc2_buf[0], ch3_buf, ch4_buf, ADC_BUF_LEN / 2U);
        Process_Block(2, ch3_buf, ADC_CH_BUF_LEN / 2U);
        Process_Block(3, ch4_buf, ADC_CH_BUF_LEN / 2U);
    }
}

void HAL_ADC_ConvCpltCallback(ADC_HandleTypeDef *hadc)
{
    if (hadc->Instance == ADC1)
    {
        Deinterleave(&adc1_buf[ADC_BUF_LEN / 2U], ch1_buf, ch2_buf, ADC_BUF_LEN / 2U);
        Process_Block(0, ch1_buf, ADC_CH_BUF_LEN / 2U);
        Process_Block(1, ch2_buf, ADC_CH_BUF_LEN / 2U);
    }
    else if (hadc->Instance == ADC2)
    {
        Deinterleave(&adc2_buf[ADC_BUF_LEN / 2U], ch3_buf, ch4_buf, ADC_BUF_LEN / 2U);
        Process_Block(2, ch3_buf, ADC_CH_BUF_LEN / 2U);
        Process_Block(3, ch4_buf, ADC_CH_BUF_LEN / 2U);
    }
}

void HAL_UART_RxCpltCallback(UART_HandleTypeDef *huart)
{
    if (huart->Instance != USART2) return;

    if (modbus_rx_len < MODBUS_RX_BUF_LEN)
        modbus_rx_buf[modbus_rx_len++] = uart_rx_byte;

    modbus_last_byte_tick = HAL_GetTick();
    HAL_UART_Receive_IT(&huart2, &uart_rx_byte, 1U);
    HAL_GPIO_TogglePin(LED_GPIO_Port, LED_Pin);
}


void HAL_TIM_IC_CaptureCallback(TIM_HandleTypeDef *htim)
{
    uint8_t  idx        = 0xFFU;
    uint8_t  rising_ch  = 0U;
    uint8_t  falling_ch = 0U;

    if      (htim->Instance == TIM2) { idx = 0U; rising_ch = HAL_TIM_ACTIVE_CHANNEL_2; falling_ch = HAL_TIM_ACTIVE_CHANNEL_1; }
    else if (htim->Instance == TIM3) { idx = 1U; rising_ch = HAL_TIM_ACTIVE_CHANNEL_2; falling_ch = HAL_TIM_ACTIVE_CHANNEL_1; }
    else if (htim->Instance == TIM4) { idx = 2U; rising_ch = HAL_TIM_ACTIVE_CHANNEL_1; falling_ch = HAL_TIM_ACTIVE_CHANNEL_2; }
    else if (htim->Instance == TIM8) { idx = 3U; rising_ch = HAL_TIM_ACTIVE_CHANNEL_1; falling_ch = HAL_TIM_ACTIVE_CHANNEL_2; }
    else return;

    /* --- Rising:  --- */
        if (htim->Channel == (HAL_TIM_ActiveChannel)rising_ch) //ch 2
        {
            uint32_t period, width;
            dbg_rise_tick = HAL_GetTick();

            if (idx == 0U)
            {
                period = HAL_TIM_ReadCapturedValue(htim, TIM_CHANNEL_2);
                width  = HAL_TIM_ReadCapturedValue(htim, TIM_CHANNEL_1);
            }
            else if (idx == 1U)
            {
                period = HAL_TIM_ReadCapturedValue(htim, TIM_CHANNEL_2);
                width  = HAL_TIM_ReadCapturedValue(htim, TIM_CHANNEL_1);
            }
            else
            {
                period = HAL_TIM_ReadCapturedValue(htim, TIM_CHANNEL_1);
                width  = HAL_TIM_ReadCapturedValue(htim, TIM_CHANNEL_2);
            }

            uint16_t width_us = (uint16_t)width;
            ch[idx].pulse_width_us_raw = width_us;



            ch[idx].pulse_period_ticks = period;
            ch[idx].pulse_width_ticks  = width;
            ch[idx].pulse_width_us     = width_us;
            ch[idx].pulse_width_prev   = width_us;
            ch[idx].pulse_period_prev  = period;
            ch[idx].adc_last_tick      = HAL_GetTick();

            if ((idx == 0U) || (idx == 1U))
            	StartAdcCapture(idx);
        }

    /* --- Falling */
    if (htim->Channel == (HAL_TIM_ActiveChannel)falling_ch)
    {
    	dbg_fall_tick = HAL_GetTick();
        if ((idx == 0U) || (idx == 1U))
        	StopAdcCapture(idx);
        return;
    }
}
/* USER CODE END 0 */

int main(void)
{
    /* USER CODE BEGIN 1 */
    /* USER CODE END 1 */

    HAL_Init();
    SystemClock_Config();

    __HAL_RCC_TIM2_CLK_ENABLE();
    __HAL_RCC_TIM3_CLK_ENABLE();
    __HAL_RCC_TIM4_CLK_ENABLE();
    __HAL_RCC_TIM8_CLK_ENABLE();

    MX_GPIO_Init();
    MX_DMA_Init();
    MX_ADC1_Init();
    MX_ADC2_Init();
    MX_DAC1_Init();
    MX_DAC3_Init();

    MX_TIM2_Init();
    MX_TIM3_Init();
    MX_TIM4_Init();
    MX_TIM8_Init();

    MX_USART2_UART_Init();
    MX_COMP1_Init();
    MX_COMP2_Init();
    MX_COMP3_Init();
    MX_COMP4_Init();

    /* USER CODE BEGIN 2 */
    HAL_ADCEx_Calibration_Start(&hadc1, ADC_SINGLE_ENDED);
    HAL_ADCEx_Calibration_Start(&hadc2, ADC_SINGLE_ENDED);

    /* DAC1: CH1 в†’ COMP1, CH2 в†’ COMP2 */
    HAL_DAC_Start(&hdac1, DAC_CHANNEL_1);
    HAL_DAC_SetValue(&hdac1, DAC_CHANNEL_1, DAC_ALIGN_12B_R, DAC_OVERCURRENT_CODE);
    HAL_DAC_Start(&hdac1, DAC_CHANNEL_2);
    HAL_DAC_SetValue(&hdac1, DAC_CHANNEL_2, DAC_ALIGN_12B_R, DAC_OVERCURRENT_CODE);

    /* DAC3: CH1 в†’ COMP3, CH2 в†’ COMP4 */
    HAL_DAC_Start(&hdac3, DAC_CHANNEL_1);
    HAL_DAC_SetValue(&hdac3, DAC_CHANNEL_1, DAC_ALIGN_12B_R, DAC_OVERCURRENT_CODE);
    HAL_DAC_Start(&hdac3, DAC_CHANNEL_2);
    HAL_DAC_SetValue(&hdac3, DAC_CHANNEL_2, DAC_ALIGN_12B_R, DAC_OVERCURRENT_CODE);

    HAL_COMP_Start(&hcomp1);
    HAL_COMP_Start(&hcomp2);
    HAL_COMP_Start(&hcomp3);
    HAL_COMP_Start(&hcomp4);

    HAL_UART_Receive_IT(&huart2, &uart_rx_byte, 1U);

    /* TIM2: CH2=period(rising), CH1=width(falling) вЂ” РєР°Рє РІ СЂР°Р±РѕС‡РµРј РѕРґРЅРѕРєР°РЅР°Р»СЊРЅРѕРј РєРѕРґРµ */
    HAL_TIM_IC_Start_IT(&htim2, TIM_CHANNEL_1);
    HAL_TIM_IC_Start_IT(&htim2, TIM_CHANNEL_2);

    /* TIM3/4/8: CH1=rising, CH2=falling */
    HAL_TIM_IC_Start_IT(&htim3, TIM_CHANNEL_1);
    HAL_TIM_IC_Start_IT(&htim3, TIM_CHANNEL_2);

    HAL_TIM_IC_Start_IT(&htim4, TIM_CHANNEL_1);
    HAL_TIM_IC_Start_IT(&htim4, TIM_CHANNEL_2);

    HAL_TIM_IC_Start_IT(&htim8, TIM_CHANNEL_1);
    HAL_TIM_IC_Start_IT(&htim8, TIM_CHANNEL_2);
    /* USER CODE END 2 */

    while (1)
    {
        ch[0].comp_overcurrent = (HAL_COMP_GetOutputLevel(&hcomp1) == COMP_OUTPUT_LEVEL_HIGH) ? 1U : 0U;
        ch[1].comp_overcurrent = (HAL_COMP_GetOutputLevel(&hcomp2) == COMP_OUTPUT_LEVEL_HIGH) ? 1U : 0U;
        ch[2].comp_overcurrent = (HAL_COMP_GetOutputLevel(&hcomp3) == COMP_OUTPUT_LEVEL_HIGH) ? 1U : 0U;
        ch[3].comp_overcurrent = (HAL_COMP_GetOutputLevel(&hcomp4) == COMP_OUTPUT_LEVEL_HIGH) ? 1U : 0U;

        for (uint8_t i = 0U; i < NUM_CHANNELS; i++)
            UpdateMeasuredValues(i);

        UpdateModbusRegisters();
        UpdateAlarmOutput();

        if ((modbus_rx_len > 0U) &&
            (!modbus_rx_ready) &&
            (!modbus_tx_busy) &&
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
            crc = (crc & 0x0001U) ? (uint16_t)((crc >> 1U) ^ 0xA001U) : (uint16_t)(crc >> 1U);
    }
    return crc;
}

static void Modbus_ResetRxState(void)
{
    __disable_irq();
    modbus_rx_ready = 0U;
    modbus_rx_len   = 0U;
    __enable_irq();
}

static void Modbus_SendResponse(uint8_t len)
{
    if (modbus_tx_busy) return;
    modbus_tx_busy = 1U;
    HAL_GPIO_WritePin(LED_GPIO_Port, LED_Pin, GPIO_PIN_RESET);
    HAL_UART_Transmit_IT(&huart2, modbus_tx_buf, len);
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
    if (modbus_rx_len < 8U) return;

    uint16_t rx_crc_calc = Modbus_CRC16(modbus_rx_buf, (uint8_t)(modbus_rx_len - 2U));
    uint16_t rx_crc_recv = (uint16_t)modbus_rx_buf[modbus_rx_len - 2U] |
                           ((uint16_t)modbus_rx_buf[modbus_rx_len - 1U] << 8U);
    if (rx_crc_calc != rx_crc_recv) return;

    uint8_t  slave = modbus_rx_buf[0];
    uint8_t  func  = modbus_rx_buf[1];
    uint16_t start = ((uint16_t)modbus_rx_buf[2] << 8U) | modbus_rx_buf[3];
    uint16_t qty   = ((uint16_t)modbus_rx_buf[4] << 8U) | modbus_rx_buf[5];

    if (slave != MODBUS_SLAVE_ADDR) return;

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
    if ((uint16_t)(3U + byte_count + 2U) > MODBUS_TX_BUF_LEN)
    {
        Modbus_SendException(slave, func, MODBUS_EX_ILLEGAL_VALUE);
        return;
    }

    uint8_t resp_len = 0U;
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

/* ---------- РРЅРёС†РёР°Р»РёР·Р°С†РёРё РїРµСЂРёС„РµСЂРёРё (РёР· CubeMX, РЅРµ С‚СЂРѕРіР°С‚СЊ) ---------- */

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
    hadc1.Init.ScanConvMode          = ADC_SCAN_ENABLE;
    hadc1.Init.EOCSelection          = ADC_EOC_SEQ_CONV;
    hadc1.Init.LowPowerAutoWait      = DISABLE;
    hadc1.Init.ContinuousConvMode    = DISABLE;
    hadc1.Init.NbrOfConversion       = 2;
    hadc1.Init.DiscontinuousConvMode = DISABLE;
    hadc1.Init.ExternalTrigConv      = ADC_SOFTWARE_START;
    hadc1.Init.ExternalTrigConvEdge  = ADC_EXTERNALTRIGCONVEDGE_NONE;
    hadc1.Init.DMAContinuousRequests = ENABLE;
    hadc1.Init.Overrun               = ADC_OVR_DATA_PRESERVED;
    hadc1.Init.OversamplingMode      = DISABLE;
    if (HAL_ADC_Init(&hadc1) != HAL_OK) Error_Handler();

    multimode.Mode = ADC_MODE_INDEPENDENT;
    if (HAL_ADCEx_MultiModeConfigChannel(&hadc1, &multimode) != HAL_OK) Error_Handler();

    /* Rank 1  */
    sConfig.Channel      = ADC_CHANNEL_3;
    sConfig.Rank         = ADC_REGULAR_RANK_1;
    sConfig.SamplingTime = ADC_SAMPLETIME_12CYCLES_5;
    sConfig.SingleDiff   = ADC_SINGLE_ENDED;
    sConfig.OffsetNumber = ADC_OFFSET_NONE;
    sConfig.Offset       = 0;
    if (HAL_ADC_ConfigChannel(&hadc1, &sConfig) != HAL_OK) Error_Handler();

    /* Rank 2 */
    sConfig.Channel      = ADC_CHANNEL_14;
    sConfig.Rank         = ADC_REGULAR_RANK_2;
    if (HAL_ADC_ConfigChannel(&hadc1, &sConfig) != HAL_OK) Error_Handler();
}

static void MX_ADC2_Init(void)
{
    ADC_ChannelConfTypeDef sConfig = {0};

    hadc2.Instance                   = ADC2;
    hadc2.Init.ClockPrescaler        = ADC_CLOCK_SYNC_PCLK_DIV2;
    hadc2.Init.Resolution            = ADC_RESOLUTION_12B;
    hadc2.Init.DataAlign             = ADC_DATAALIGN_RIGHT;
    hadc2.Init.GainCompensation      = 0;
    hadc2.Init.ScanConvMode          = ADC_SCAN_ENABLE;
    hadc2.Init.EOCSelection          = ADC_EOC_SINGLE_CONV;
    hadc2.Init.LowPowerAutoWait      = DISABLE;
    hadc2.Init.ContinuousConvMode    = DISABLE;
    hadc2.Init.NbrOfConversion       = 2;
    hadc2.Init.DiscontinuousConvMode = DISABLE;
    hadc2.Init.ExternalTrigConv      = ADC_SOFTWARE_START;
    hadc2.Init.ExternalTrigConvEdge  = ADC_EXTERNALTRIGCONVEDGE_NONE;
    hadc2.Init.DMAContinuousRequests = ENABLE;
    hadc2.Init.Overrun               = ADC_OVR_DATA_PRESERVED;
    hadc2.Init.OversamplingMode      = DISABLE;
    if (HAL_ADC_Init(&hadc2) != HAL_OK) Error_Handler();

    sConfig.Channel      = ADC_CHANNEL_3;
    sConfig.Rank         = ADC_REGULAR_RANK_1;
    sConfig.SamplingTime = ADC_SAMPLETIME_12CYCLES_5;
    sConfig.SingleDiff   = ADC_SINGLE_ENDED;
    sConfig.OffsetNumber = ADC_OFFSET_NONE;
    sConfig.Offset       = 0;
    if (HAL_ADC_ConfigChannel(&hadc2, &sConfig) != HAL_OK) Error_Handler();

    sConfig.Channel      = ADC_CHANNEL_4;
    sConfig.Rank         = ADC_REGULAR_RANK_2;
    sConfig.SamplingTime = ADC_SAMPLETIME_12CYCLES_5;
    sConfig.SingleDiff   = ADC_SINGLE_ENDED;
    sConfig.OffsetNumber = ADC_OFFSET_NONE;
    sConfig.Offset       = 0;
    if (HAL_ADC_ConfigChannel(&hadc2, &sConfig) != HAL_OK) Error_Handler();
}

static void MX_COMP1_Init(void)
{
    hcomp1.Instance          = COMP1;
    hcomp1.Init.InputPlus    = COMP_INPUT_PLUS_IO2;
    hcomp1.Init.InputMinus   = COMP_INPUT_MINUS_DAC1_CH1;
    hcomp1.Init.OutputPol    = COMP_OUTPUTPOL_NONINVERTED;
    hcomp1.Init.Hysteresis   = COMP_HYSTERESIS_NONE;
    hcomp1.Init.BlankingSrce = COMP_BLANKINGSRC_NONE;
    hcomp1.Init.TriggerMode  = COMP_TRIGGERMODE_NONE;
    if (HAL_COMP_Init(&hcomp1) != HAL_OK) Error_Handler();
}

static void MX_COMP2_Init(void)
{
    hcomp2.Instance          = COMP2;
    hcomp2.Init.InputPlus    = COMP_INPUT_PLUS_IO2;
    hcomp2.Init.InputMinus   = COMP_INPUT_MINUS_DAC1_CH2;
    hcomp2.Init.OutputPol    = COMP_OUTPUTPOL_NONINVERTED;
    hcomp2.Init.Hysteresis   = COMP_HYSTERESIS_NONE;
    hcomp2.Init.BlankingSrce = COMP_BLANKINGSRC_NONE;
    hcomp2.Init.TriggerMode  = COMP_TRIGGERMODE_NONE;
    if (HAL_COMP_Init(&hcomp2) != HAL_OK) Error_Handler();
}

static void MX_COMP3_Init(void)
{
    hcomp3.Instance          = COMP3;
    hcomp3.Init.InputPlus    = COMP_INPUT_PLUS_IO1;
    hcomp3.Init.InputMinus   = COMP_INPUT_MINUS_DAC3_CH1;
    hcomp3.Init.OutputPol    = COMP_OUTPUTPOL_NONINVERTED;
    hcomp3.Init.Hysteresis   = COMP_HYSTERESIS_NONE;
    hcomp3.Init.BlankingSrce = COMP_BLANKINGSRC_NONE;
    hcomp3.Init.TriggerMode  = COMP_TRIGGERMODE_NONE;
    if (HAL_COMP_Init(&hcomp3) != HAL_OK) Error_Handler();
}

static void MX_COMP4_Init(void)
{
    hcomp4.Instance          = COMP4;
    hcomp4.Init.InputPlus    = COMP_INPUT_PLUS_IO1;
    hcomp4.Init.InputMinus   = COMP_INPUT_MINUS_DAC3_CH2;
    hcomp4.Init.OutputPol    = COMP_OUTPUTPOL_NONINVERTED;
    hcomp4.Init.Hysteresis   = COMP_HYSTERESIS_NONE;
    hcomp4.Init.BlankingSrce = COMP_BLANKINGSRC_NONE;
    hcomp4.Init.TriggerMode  = COMP_TRIGGERMODE_NONE;
    if (HAL_COMP_Init(&hcomp4) != HAL_OK) Error_Handler();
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
    if (HAL_DAC_ConfigChannel(&hdac1, &sConfig, DAC_CHANNEL_2) != HAL_OK) Error_Handler();
}

static void MX_DAC3_Init(void)
{
    DAC_ChannelConfTypeDef sConfig = {0};

    hdac3.Instance = DAC3;
    if (HAL_DAC_Init(&hdac3) != HAL_OK) Error_Handler();

    sConfig.DAC_HighFrequency           = DAC_HIGH_FREQUENCY_INTERFACE_MODE_AUTOMATIC;
    sConfig.DAC_DMADoubleDataMode       = DISABLE;
    sConfig.DAC_SignedFormat            = DISABLE;
    sConfig.DAC_SampleAndHold           = DAC_SAMPLEANDHOLD_DISABLE;
    sConfig.DAC_Trigger                 = DAC_TRIGGER_NONE;
    sConfig.DAC_Trigger2                = DAC_TRIGGER_NONE;
    sConfig.DAC_OutputBuffer            = DAC_OUTPUTBUFFER_DISABLE;
    sConfig.DAC_ConnectOnChipPeripheral = DAC_CHIPCONNECT_INTERNAL;
    sConfig.DAC_UserTrimming            = DAC_TRIMMING_FACTORY;
    if (HAL_DAC_ConfigChannel(&hdac3, &sConfig, DAC_CHANNEL_1) != HAL_OK) Error_Handler();
    if (HAL_DAC_ConfigChannel(&hdac3, &sConfig, DAC_CHANNEL_2) != HAL_OK) Error_Handler();
}

/*
 * TIM2 вЂ” РєР°РЅР°Р» 1 (32-Р±РёС‚, prescaler 7 в†’ 1 С‚РёРє = 0.5 РјРєСЃ РїСЂРё 16 РњР“С†)
 * Slave Reset РїРѕ TI2FP2 (falling) СЃРѕРіР»Р°СЃРЅРѕ CubeMX.
 * CH2 = DIRECTTI falling (РїРµСЂРёРѕРґ РґРѕ СЃР»РµРґСѓСЋС‰РµРіРѕ falling)
 * CH1 = INDIRECTTI rising (С€РёСЂРёРЅР° HIGH)
 *
 * Р’РќРРњРђРќРР•: Р’ СЂР°Р±РѕС‡РµРј РѕРґРЅРѕРєР°РЅР°Р»СЊРЅРѕРј РєРѕРґРµ Р»РѕРіРёРєР° Р±С‹Р»Р° РѕР±СЂР°С‚РЅРѕР№
 * (CH2=rising=period, CH1=falling=width, Slave=RISING).
 * CubeMX СЃРіРµРЅРµСЂРёСЂРѕРІР°Р» Slave reset РїРѕ FALLING Рё РїРѕРјРµРЅСЏР» РїРѕР»СЏСЂРЅРѕСЃС‚Рё.
 * Р•СЃР»Рё РЅСѓР¶РЅРѕ РІРµСЂРЅСѓС‚СЊ РїРѕРІРµРґРµРЅРёРµ СЂР°Р±РѕС‡РµРіРѕ РєРѕРґР° вЂ” РёСЃРїСЂР°РІСЊ:
 *   sSlaveConfig.TriggerPolarity = TIM_TRIGGERPOLARITY_RISING
 *   CH2: ICPolarity = RISING, ICSelection = DIRECTTI  (period)
 *   CH1: ICPolarity = FALLING, ICSelection = INDIRECTTI (width)
 * Рё РІ HAL_TIM_IC_CaptureCallback РґР»СЏ TIM2 РїРѕРјРµРЅСЏР№ rising_ch/falling_ch.
 */
static void MX_TIM2_Init(void)
{
    TIM_ClockConfigTypeDef  sClockSourceConfig = {0};
    TIM_SlaveConfigTypeDef  sSlaveConfig       = {0};
    TIM_MasterConfigTypeDef sMasterConfig      = {0};
    TIM_IC_InitTypeDef      sConfigIC          = {0};

    htim2.Instance               = TIM2;
    htim2.Init.Prescaler         = 15;   /* 1 С‚РёРє = 1 РјРєСЃ РїСЂРё 16 РњР“С† */
    htim2.Init.CounterMode       = TIM_COUNTERMODE_UP;
    htim2.Init.Period            = 0xFFFFFFFFU;
    htim2.Init.ClockDivision     = TIM_CLOCKDIVISION_DIV1;
    htim2.Init.AutoReloadPreload = TIM_AUTORELOAD_PRELOAD_DISABLE;
    if (HAL_TIM_IC_Init(&htim2) != HAL_OK) Error_Handler();

    sClockSourceConfig.ClockSource = TIM_CLOCKSOURCE_INTERNAL;
    if (HAL_TIM_ConfigClockSource(&htim2, &sClockSourceConfig) != HAL_OK) Error_Handler();

    /* CH2: DIRECTTI, RISING вЂ” РїРµСЂРёРѕРґ Рё СЃС‚Р°СЂС‚ РѕРєРЅР° */
    sConfigIC.ICPolarity  = TIM_INPUTCHANNELPOLARITY_RISING;
    sConfigIC.ICSelection = TIM_ICSELECTION_DIRECTTI;
    sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
    sConfigIC.ICFilter    = 8;
    if (HAL_TIM_IC_ConfigChannel(&htim2, &sConfigIC, TIM_CHANNEL_2) != HAL_OK) Error_Handler();

    /* CH1: INDIRECTTI, FALLING вЂ” С€РёСЂРёРЅР° Рё СЃС‚РѕРї РѕРєРЅР° */
    sConfigIC.ICPolarity  = TIM_INPUTCHANNELPOLARITY_FALLING;
    sConfigIC.ICSelection = TIM_ICSELECTION_INDIRECTTI;
    sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
    sConfigIC.ICFilter    = 8;
    if (HAL_TIM_IC_ConfigChannel(&htim2, &sConfigIC, TIM_CHANNEL_1) != HAL_OK) Error_Handler();

    /* Slave reset РїРѕ TI2FP2 rising вЂ” РєР°Рє РІ СЃС‚Р°СЂРѕР№ СЂР°Р±РѕС‡РµР№ РІРµСЂСЃРёРё */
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

/* TIM3 вЂ” РєР°РЅР°Р» 2 (16-Р±РёС‚, prescaler 0 в†’ 1 С‚РёРє = ~62.5 РЅСЃ РїСЂРё 16 РњР“С†) */
static void MX_TIM3_Init(void)
{
    TIM_ClockConfigTypeDef  sClockSourceConfig = {0};
    TIM_SlaveConfigTypeDef  sSlaveConfig       = {0};
    TIM_MasterConfigTypeDef sMasterConfig      = {0};
    TIM_IC_InitTypeDef      sConfigIC          = {0};

    htim3.Instance               = TIM3;
    htim3.Init.Prescaler         = 15;   /* 1 С‚РёРє = 1 РјРєСЃ РїСЂРё 16 РњР“С† */
    htim3.Init.CounterMode       = TIM_COUNTERMODE_UP;
    htim3.Init.Period            = 0xFFFFU;
    htim3.Init.ClockDivision     = TIM_CLOCKDIVISION_DIV1;
    htim3.Init.AutoReloadPreload = TIM_AUTORELOAD_PRELOAD_DISABLE;
    if (HAL_TIM_IC_Init(&htim3) != HAL_OK) Error_Handler();

    sClockSourceConfig.ClockSource = TIM_CLOCKSOURCE_INTERNAL;
    if (HAL_TIM_ConfigClockSource(&htim3, &sClockSourceConfig) != HAL_OK) Error_Handler();

    /* CH2: DIRECTTI, RISING вЂ” РїРµСЂРёРѕРґ Рё СЃС‚Р°СЂС‚ РѕРєРЅР° (РІРЅРµС€РЅРёР№ РІС…РѕРґ РЅР° PA4) */
    sConfigIC.ICPolarity  = TIM_INPUTCHANNELPOLARITY_RISING;
    sConfigIC.ICSelection = TIM_ICSELECTION_DIRECTTI;
    sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
    sConfigIC.ICFilter    = 8;
    if (HAL_TIM_IC_ConfigChannel(&htim3, &sConfigIC, TIM_CHANNEL_2) != HAL_OK) Error_Handler();

    /* CH1: INDIRECTTI, FALLING вЂ” С€РёСЂРёРЅР° Рё СЃС‚РѕРї РѕРєРЅР° (РѕС‚ TI2) */
    sConfigIC.ICPolarity  = TIM_INPUTCHANNELPOLARITY_FALLING;
    sConfigIC.ICSelection = TIM_ICSELECTION_INDIRECTTI;
    sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
    sConfigIC.ICFilter    = 8;
    if (HAL_TIM_IC_ConfigChannel(&htim3, &sConfigIC, TIM_CHANNEL_1) != HAL_OK) Error_Handler();

    /* Slave reset РїРѕ TI2FP2 rising */
    sSlaveConfig.SlaveMode        = TIM_SLAVEMODE_RESET;
    sSlaveConfig.InputTrigger     = TIM_TS_TI2FP2;
    sSlaveConfig.TriggerPolarity  = TIM_TRIGGERPOLARITY_RISING;
    sSlaveConfig.TriggerPrescaler = TIM_ICPSC_DIV1;
    sSlaveConfig.TriggerFilter    = 0;
    if (HAL_TIM_SlaveConfigSynchro(&htim3, &sSlaveConfig) != HAL_OK) Error_Handler();

    sMasterConfig.MasterOutputTrigger = TIM_TRGO_RESET;
    sMasterConfig.MasterSlaveMode     = TIM_MASTERSLAVEMODE_DISABLE;
    if (HAL_TIMEx_MasterConfigSynchronization(&htim3, &sMasterConfig) != HAL_OK) Error_Handler();

    HAL_NVIC_SetPriority(TIM3_IRQn, 0, 0);
    HAL_NVIC_EnableIRQ(TIM3_IRQn);
}

/* TIM4 вЂ” РєР°РЅР°Р» 3 */
static void MX_TIM4_Init(void)
{
    TIM_ClockConfigTypeDef  sClockSourceConfig = {0};
    TIM_SlaveConfigTypeDef  sSlaveConfig       = {0};
    TIM_MasterConfigTypeDef sMasterConfig      = {0};
    TIM_IC_InitTypeDef      sConfigIC          = {0};

    htim4.Instance               = TIM4;
    htim4.Init.Prescaler         = 15;   /* 1 С‚РёРє = 1 РјРєСЃ РїСЂРё 16 РњР“С† */
    htim4.Init.CounterMode       = TIM_COUNTERMODE_UP;
    htim4.Init.Period            = 0xFFFFU;
    htim4.Init.ClockDivision     = TIM_CLOCKDIVISION_DIV1;
    htim4.Init.AutoReloadPreload = TIM_AUTORELOAD_PRELOAD_DISABLE;
    if (HAL_TIM_IC_Init(&htim4) != HAL_OK) Error_Handler();

    sClockSourceConfig.ClockSource = TIM_CLOCKSOURCE_INTERNAL;
    if (HAL_TIM_ConfigClockSource(&htim4, &sClockSourceConfig) != HAL_OK) Error_Handler();

    /* CH1: DIRECTTI, RISING вЂ” РїРµСЂРёРѕРґ Рё СЃС‚Р°СЂС‚ РѕРєРЅР° */
    sConfigIC.ICPolarity  = TIM_INPUTCHANNELPOLARITY_RISING;
    sConfigIC.ICSelection = TIM_ICSELECTION_DIRECTTI;
    sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
    sConfigIC.ICFilter    = 8;
    if (HAL_TIM_IC_ConfigChannel(&htim4, &sConfigIC, TIM_CHANNEL_1) != HAL_OK) Error_Handler();

    /* CH2: INDIRECTTI, FALLING вЂ” С€РёСЂРёРЅР° Рё СЃС‚РѕРї РѕРєРЅР° */
    sConfigIC.ICPolarity  = TIM_INPUTCHANNELPOLARITY_FALLING;
    sConfigIC.ICSelection = TIM_ICSELECTION_INDIRECTTI;
    sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
    sConfigIC.ICFilter    = 8;
    if (HAL_TIM_IC_ConfigChannel(&htim4, &sConfigIC, TIM_CHANNEL_2) != HAL_OK) Error_Handler();

    /* Slave reset РїРѕ TI1FP1 rising */
    sSlaveConfig.SlaveMode        = TIM_SLAVEMODE_RESET;
    sSlaveConfig.InputTrigger     = TIM_TS_TI1FP1;
    sSlaveConfig.TriggerPolarity  = TIM_TRIGGERPOLARITY_RISING;
    sSlaveConfig.TriggerPrescaler = TIM_ICPSC_DIV1;
    sSlaveConfig.TriggerFilter    = 0;
    if (HAL_TIM_SlaveConfigSynchro(&htim4, &sSlaveConfig) != HAL_OK) Error_Handler();

    sMasterConfig.MasterOutputTrigger = TIM_TRGO_RESET;
    sMasterConfig.MasterSlaveMode     = TIM_MASTERSLAVEMODE_DISABLE;
    if (HAL_TIMEx_MasterConfigSynchronization(&htim4, &sMasterConfig) != HAL_OK) Error_Handler();

    HAL_NVIC_SetPriority(TIM4_IRQn, 0, 0);
    HAL_NVIC_EnableIRQ(TIM4_IRQn);
}

/* TIM8 вЂ” РєР°РЅР°Р» 4 (СЂР°СЃС€РёСЂРµРЅРЅС‹Р№ С‚Р°Р№РјРµСЂ, РЅСѓР¶РµРЅ MasterOutputTrigger2) */
static void MX_TIM8_Init(void)
{
    TIM_ClockConfigTypeDef  sClockSourceConfig = {0};
    TIM_SlaveConfigTypeDef  sSlaveConfig       = {0};
    TIM_MasterConfigTypeDef sMasterConfig      = {0};
    TIM_IC_InitTypeDef      sConfigIC          = {0};

    htim8.Instance               = TIM8;
    htim8.Init.Prescaler         = 15;   /* 1 С‚РёРє = 1 РјРєСЃ РїСЂРё 16 РњР“С† */
    htim8.Init.CounterMode       = TIM_COUNTERMODE_UP;
    htim8.Init.Period            = 0xFFFFU;
    htim8.Init.ClockDivision     = TIM_CLOCKDIVISION_DIV1;
    htim8.Init.RepetitionCounter = 0;
    htim8.Init.AutoReloadPreload = TIM_AUTORELOAD_PRELOAD_DISABLE;
    if (HAL_TIM_IC_Init(&htim8) != HAL_OK) Error_Handler();

    sClockSourceConfig.ClockSource = TIM_CLOCKSOURCE_INTERNAL;
    if (HAL_TIM_ConfigClockSource(&htim8, &sClockSourceConfig) != HAL_OK) Error_Handler();

    /* CH1: DIRECTTI, RISING вЂ” РїРµСЂРёРѕРґ Рё СЃС‚Р°СЂС‚ РѕРєРЅР° */
    sConfigIC.ICPolarity  = TIM_INPUTCHANNELPOLARITY_RISING;
    sConfigIC.ICSelection = TIM_ICSELECTION_DIRECTTI;
    sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
    sConfigIC.ICFilter    = 8;
    if (HAL_TIM_IC_ConfigChannel(&htim8, &sConfigIC, TIM_CHANNEL_1) != HAL_OK) Error_Handler();

    /* CH2: INDIRECTTI, FALLING вЂ” С€РёСЂРёРЅР° Рё СЃС‚РѕРї РѕРєРЅР° */
    sConfigIC.ICPolarity  = TIM_INPUTCHANNELPOLARITY_FALLING;
    sConfigIC.ICSelection = TIM_ICSELECTION_INDIRECTTI;
    sConfigIC.ICPrescaler = TIM_ICPSC_DIV1;
    sConfigIC.ICFilter    = 8;
    if (HAL_TIM_IC_ConfigChannel(&htim8, &sConfigIC, TIM_CHANNEL_2) != HAL_OK) Error_Handler();

    /* Slave reset РїРѕ TI1FP1 rising */
    sSlaveConfig.SlaveMode        = TIM_SLAVEMODE_RESET;
    sSlaveConfig.InputTrigger     = TIM_TS_TI1FP1;
    sSlaveConfig.TriggerPolarity  = TIM_TRIGGERPOLARITY_RISING;
    sSlaveConfig.TriggerPrescaler = TIM_ICPSC_DIV1;
    sSlaveConfig.TriggerFilter    = 0;
    if (HAL_TIM_SlaveConfigSynchro(&htim8, &sSlaveConfig) != HAL_OK) Error_Handler();

    sMasterConfig.MasterOutputTrigger  = TIM_TRGO_RESET;
    sMasterConfig.MasterOutputTrigger2 = TIM_TRGO2_RESET;
    sMasterConfig.MasterSlaveMode      = TIM_MASTERSLAVEMODE_DISABLE;
    if (HAL_TIMEx_MasterConfigSynchronization(&htim8, &sMasterConfig) != HAL_OK) Error_Handler();

    HAL_NVIC_SetPriority(TIM8_CC_IRQn, 0, 0);
    HAL_NVIC_EnableIRQ(TIM8_CC_IRQn);
}

static void MX_USART2_UART_Init(void)
{
    huart2.Instance                    = USART2;
    huart2.Init.BaudRate               = 115200;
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

    HAL_NVIC_SetPriority(DMA1_Channel1_IRQn, 0, 0);
    HAL_NVIC_EnableIRQ(DMA1_Channel1_IRQn);

    HAL_NVIC_SetPriority(DMA1_Channel2_IRQn, 0, 0);
    HAL_NVIC_EnableIRQ(DMA1_Channel2_IRQn);
}

static void MX_GPIO_Init(void)
{
    GPIO_InitTypeDef GPIO_InitStruct = {0};

    __HAL_RCC_GPIOA_CLK_ENABLE();
    __HAL_RCC_GPIOB_CLK_ENABLE();
    __HAL_RCC_GPIOC_CLK_ENABLE();
    __HAL_RCC_GPIOF_CLK_ENABLE();
    __HAL_RCC_GPIOG_CLK_ENABLE();

    HAL_GPIO_WritePin(ALARM_GPIO_Port, ALARM_Pin, GPIO_PIN_RESET);
    HAL_GPIO_WritePin(LED_GPIO_Port,   LED_Pin,   GPIO_PIN_RESET);

    /* РђРЅР°Р»РѕРіРѕРІС‹Рµ/РЅРµРёСЃРїРѕР»СЊР·СѓРµРјС‹Рµ РїРёРЅС‹ вЂ” CubeMX */
    GPIO_InitStruct.Mode = GPIO_MODE_ANALOG;
    GPIO_InitStruct.Pull = GPIO_NOPULL;

    GPIO_InitStruct.Pin = GPIO_PIN_13 | GPIO_PIN_14 | GPIO_PIN_15 |
                          GPIO_PIN_4  | GPIO_PIN_10 | GPIO_PIN_11;
    HAL_GPIO_Init(GPIOC, &GPIO_InitStruct);

    GPIO_InitStruct.Pin = GPIO_PIN_0 | GPIO_PIN_1;
    HAL_GPIO_Init(GPIOF, &GPIO_InitStruct);

    GPIO_InitStruct.Pin = GPIO_PIN_10;
    HAL_GPIO_Init(GPIOG, &GPIO_InitStruct);

    GPIO_InitStruct.Pin = GPIO_PIN_5 | GPIO_PIN_8 | GPIO_PIN_9 | GPIO_PIN_10;
    HAL_GPIO_Init(GPIOA, &GPIO_InitStruct);

    GPIO_InitStruct.Pin = GPIO_PIN_2 | GPIO_PIN_10 | GPIO_PIN_13 | GPIO_PIN_14 |
                          GPIO_PIN_15 | GPIO_PIN_5 | GPIO_PIN_7 | GPIO_PIN_9;
    HAL_GPIO_Init(GPIOB, &GPIO_InitStruct);

    /* PA0 вЂ” analog, РєР°Рє РІ СЃС‚Р°СЂРѕР№ СЂР°Р±РѕС‡РµР№ РІРµСЂСЃРёРё.
       TIM2_CH1 Р·РґРµСЃСЊ РёСЃРїРѕР»СЊР·СѓРµС‚СЃСЏ РєР°Рє INDIRECTTI РѕС‚ TI2, РѕС‚РґРµР»СЊРЅС‹Р№ РІРЅРµС€РЅРёР№ РІС…РѕРґ РЅРµ РЅСѓР¶РµРЅ. */
    GPIO_InitStruct.Pin  = GPIO_PIN_0;
    GPIO_InitStruct.Mode = GPIO_MODE_ANALOG;
    GPIO_InitStruct.Pull = GPIO_NOPULL;
    HAL_GPIO_Init(GPIOA, &GPIO_InitStruct);

    /* PA1 вЂ” TIM2_CH2, РѕСЃРЅРѕРІРЅРѕР№ РІС…РѕРґ РёРјРїСѓР»СЊСЃРѕРІ РґР»СЏ 1 РєР°РЅР°Р»Р° */
    GPIO_InitStruct.Pin       = GPIO_PIN_1;
    GPIO_InitStruct.Mode      = GPIO_MODE_AF_PP;
    GPIO_InitStruct.Pull      = GPIO_PULLDOWN;
    GPIO_InitStruct.Speed     = GPIO_SPEED_FREQ_HIGH;
    GPIO_InitStruct.Alternate = GPIO_AF1_TIM2;
    HAL_GPIO_Init(GPIOA, &GPIO_InitStruct);

    /* PA3 вЂ” USART2_RX
       Р’РќРРњРђРќРР•: РІ СЃС‚Р°СЂРѕРј РїСЂРѕРµРєС‚Рµ Р±С‹Р» РєРѕРјРјРµРЅС‚Р°СЂРёР№, С‡С‚Рѕ COMP1 IO2 С‚РѕР¶Рµ РјРѕР¶РµС‚ СЃРёРґРµС‚СЊ РЅР° PA3. */
    GPIO_InitStruct.Pin       = GPIO_PIN_3;
    GPIO_InitStruct.Mode      = GPIO_MODE_AF_PP;
    GPIO_InitStruct.Pull      = GPIO_PULLUP;
    GPIO_InitStruct.Speed     = GPIO_SPEED_FREQ_HIGH;
    GPIO_InitStruct.Alternate = GPIO_AF7_USART2;
    HAL_GPIO_Init(GPIOA, &GPIO_InitStruct);

    /* PA4 вЂ” TIM3_CH2 */
    GPIO_InitStruct.Pin       = GPIO_PIN_4;
    GPIO_InitStruct.Mode      = GPIO_MODE_AF_PP;
    GPIO_InitStruct.Pull      = GPIO_PULLDOWN;          /* РєР°Рє РЅР° РІС…РѕРґР°С… TIM2 */
    GPIO_InitStruct.Speed     = GPIO_SPEED_FREQ_HIGH;
    GPIO_InitStruct.Alternate = GPIO_AF2_TIM3;          /* СѓС‚РѕС‡РЅРё РїРѕ РґР°С‚Р°С€РёС‚Сѓ: РґР»СЏ G4 TIM3 РѕР±С‹С‡РЅРѕ AF2 */
    HAL_GPIO_Init(GPIOA, &GPIO_InitStruct);

    /* PB4 вЂ” TIM3_CH1 */
    GPIO_InitStruct.Pin       = GPIO_PIN_4;
    GPIO_InitStruct.Mode      = GPIO_MODE_AF_PP;
    GPIO_InitStruct.Pull      = GPIO_PULLDOWN;
    GPIO_InitStruct.Speed     = GPIO_SPEED_FREQ_HIGH;
    GPIO_InitStruct.Alternate = GPIO_AF2_TIM3;
    HAL_GPIO_Init(GPIOB, &GPIO_InitStruct);

    /* PB11 вЂ” ADC1_IN14 */
    GPIO_InitStruct.Pin  = GPIO_PIN_11;
    GPIO_InitStruct.Mode = GPIO_MODE_ANALOG;
    GPIO_InitStruct.Pull = GPIO_NOPULL;
    HAL_GPIO_Init(GPIOB, &GPIO_InitStruct);

    /* ALARM */
    GPIO_InitStruct.Pin   = ALARM_Pin;
    GPIO_InitStruct.Mode  = GPIO_MODE_OUTPUT_PP;
    GPIO_InitStruct.Pull  = GPIO_NOPULL;
    GPIO_InitStruct.Speed = GPIO_SPEED_FREQ_LOW;
    HAL_GPIO_Init(ALARM_GPIO_Port, &GPIO_InitStruct);

    /* LED */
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
