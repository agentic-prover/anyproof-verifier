#!/bin/sh
set -eu
cd "$(dirname "$0")"
command -v claude >/dev/null || { echo "Install Claude Code first." >&2; exit 1; }
[ -x .venv/bin/python ] || { echo "Run sh install.sh --crosshair first." >&2; exit 1; }
.venv/bin/python -I enable.py
claude plugin marketplace add ./local-marketplace
claude plugin install anyproof@anyproof-local --scope user
echo 'Restart Claude Code and use claude normally. Keep the installation folder in place.'
