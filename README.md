# RC30 Trading Engine

Private repository for the RC30 NIFTY/SENSEX intraday options trading engine.

## Safety and configuration

- The engine defaults to paper mode unless an explicit live mode is selected.
- Never commit `config.json`, `settings.json`, access tokens, broker credentials, audit logs, market-data captures, learning state, or trade outcomes.
- Create local `config.json` and `settings.json` from the `.example.json` templates.
- Review Upstox product settings and broker-side order permissions before any live session.

## Requirements

- Python 3.10+
- Windows recommended for the Tk GUI and native sound notifications.
- Install dependencies with `python -m pip install -r requirements.txt`.
- Tkinter must be available in the Python installation.

## Run

Paper mode: `python RC30_Trading_Engine.py --paper`

Live mode requires deliberate selection: `python RC30_Trading_Engine.py --live`

Do not use live mode until credentials, capital, product type, market-data connectivity, and broker order behaviour have been independently verified.

## Regression checks

- `python RC30_Trading_Engine.py --rc30-tests`
- `python RC30_Trading_Engine.py --smoke-test`

The tests are local regression checks; passing them does not establish profitability or guarantee live-broker execution.