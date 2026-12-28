#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh install.sh --quick "$@"
sh ap.sh demo
exec sh ap.sh setup
