# RC30 Trading Engine

RC30 is a Python-based intraday options trading engine for **NIFTY and SENSEX**, using **Upstox** for market data and (when Live mode is selected) broker order execution.

The engine retains a hybrid strategy:
- Directional and momentum trading is the primary strategy.
- A premium-range scalper is an alternative module for sideways conditions.
- Option-premium price action is the primary execution input; index data provides market regime and higher-timeframe context.
- The engine includes signal scoring, position management, risk limits, re-entry controls, market-data capture, trade audit and outcome tracking.

## Execution modes

Execution mode is selected when the program starts. Running the script normally opens the mode selector in the application.

- **Paper** — simulated trading through the internal PaperBroker. Orders are simulated; no broker orders are placed.
- **Live** — uses the Upstox LiveBroker. Real orders may be submitted to the connected Upstox account. Live preflight and broker checks run before trading starts.

You can also select a mode from the command line:

```bash
python RC30_Trading_Engine.py --paper
python RC30_Trading_Engine.py --live
```

For Paper mode without the GUI:

```bash
python RC30_Trading_Engine.py --no-gui
```

Do not pass both `--paper` and `--live`. If no mode argument is supplied, the normal GUI launch presents the mode selector.

**Important:** The program loads both `config.json` and `settings.json` at startup in either mode. A valid Upstox access token must be present in `config.json`, because the engine connects to Upstox for market data. Paper mode prevents broker order placement; it does not mean the application runs without an Upstox connection.

## Installation

Use Python 3.10 or later on Windows. Tkinter is required for the graphical interface and is included with most standard Windows Python installations.

Install the Python packages:

```bash
pip install -r requirements.txt
```

The engine uses NumPy, pandas and Requests. The Upstox Python SDK is included in the requirements; the source also has an optional import for the SDK. The application uses Upstox API endpoints for market data and live execution.

## Configuration files

Keep these two files in the same directory as `RC30_Trading_Engine.py`. Copy the example files and rename the copies:

- `config.example.json` → `config.json`
- `settings.example.json` → `settings.json`

The example files are templates. They are not operational credentials or a recommendation for trading capital or risk.

### 1. config.json — Upstox authentication

Example:

```json
{
  "algo_trading_token": "PASTE_YOUR_UPSTOX_ACCESS_TOKEN_HERE"
}
```

- `algo_trading_token` — Upstox API access token used by the engine.
- The code also accepts `access_token` as an alternative key.
- Do not put an analytics-only/read-only token here for Live trading.
- Access tokens are sensitive. Never commit `config.json` to GitHub, share it, or include it in screenshots. The repository contains only `config.example.json` with a placeholder.

Obtain and refresh the token through your Upstox developer/API application according to Upstox's authentication process. Tokens expire; replace the value when required.

### 2. settings.json — capital, order product and risk parameters

Example:

```json
{
  "capital": 60000,
  "product": "D",
  "daily_max_loss_pct": 0.30,
  "daily_tp_pct": 0.15,
  "stop_loss_pct": 0.10
}
```

| Setting | Meaning |
|---|---|
| `capital` | Starting trading capital in rupees. Must be greater than zero. |
| `product` | Upstox order product: `"D"` for Delivery/NRML or `"I"` for Intraday. If omitted, the engine default is `"D"`. |
| `daily_max_loss_pct` | Daily loss limit as a fraction of starting daily capital. `0.30` means 30%. |
| `daily_tp_pct` | Daily profit stop as a fraction of starting daily capital. `0.15` means 15%. |
| `stop_loss_pct` | Per-trade hard stop fraction. The code caps this at 10%; a larger configured value is not allowed to widen the hard stop. |

The following optional settings are also read by the program:

| Optional setting | Meaning | Default if omitted |
|---|---|---:|
| `target_pct` | Normal secondary target fraction | 0.20 (20%) |
| `trail_start_pct` | Gain at which the normal trailing logic activates | 0.15 (15%) |
| `trail_giveback_pct` | Trailing giveback fraction | 0.06 (6%) |

Percentage settings are decimal fractions, not whole-number percentages. For example, enter `0.10` for 10%, not `10`.

**Upstox product warning:** `D` is Delivery/NRML and does not receive Upstox's intraday auto-square-off. The engine is designed to force an exit before the market close, but a failed exit can leave a Delivery/NRML position open. Understand the selected product and monitor the broker position. Set `"product": "I"` only if Intraday is the intended Upstox product for your account and instruments.

## Starting the engine

1. Install the dependencies.
2. Create `config.json` and `settings.json` from the example files.
3. Enter a valid Upstox access token in `config.json`.
4. Set your intended capital, order product and risk parameters in `settings.json`.
5. Run `python RC30_Trading_Engine.py`.
6. Select Paper or Live in the startup mode selector.

Start with Paper mode to check connectivity, market data and application behaviour before considering Live mode. Selecting Live can place real orders. Confirm the Upstox account, token, product, available funds, position size and risk settings before enabling it.

## Data and generated files

The engine creates local runtime files alongside the script. Depending on the modules used, these include learning data, audit events, market-data captures/backfill, outcome records and news state. These are runtime data, not configuration files. They may contain account/trading activity and should not be committed to a public or shared repository.

Keep personal credentials, local configuration and runtime data out of version control.

## Tests

The script includes built-in regression and smoke tests. Run the available suites with:

```bash
python RC30_Trading_Engine.py --rc30-tests
python RC30_Trading_Engine.py --smoke-test
```

A passing test suite verifies the covered software behaviours only. It does not establish profitability, eliminate execution risk, or guarantee that live orders will fill as expected.

## Risk notice

Options trading involves substantial risk, including rapid loss of capital. Paper results may differ from live execution because of liquidity, spreads, slippage, latency, partial fills, exchange/broker conditions and rejected or delayed orders. This software is not a guarantee of returns. The operator is responsible for configuration, supervision and all trading decisions.


## Licence and permitted use

RC30 is licensed under the **PolyForm Noncommercial License 1.0.0**. See the [LICENSE](LICENSE) file and the [official licence text](https://polyformproject.org/licenses/noncommercial/1.0.0).

The licence permits qualifying non-commercial use, modification and redistribution, subject to its terms. Commercial use is not permitted under this licence. Anyone wishing to use RC30 commercially must obtain a separate written commercial licence from the copyright owner before doing so.

**Important:** PolyForm Noncommercial is a source-available, non-commercial licence; it is not an OSI-approved open-source licence. The licence's definitions and permitted-purpose provisions control. In particular, it expressly addresses personal research, experimentation, testing, hobby use and specified non-commercial organizations. Do not assume that every activity involving a business, income, sponsorship, paid service or trading account is automatically permitted or prohibited without applying the actual licence terms.

The copyright owner may separately offer commercial permissions under a written agreement. No commercial rights are granted merely by viewing, downloading, forking or starring this repository.
