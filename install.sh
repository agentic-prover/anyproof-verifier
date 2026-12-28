#!/bin/sh
set -eu
cd "$(dirname "$0")"
py=${PYTHON:-python3}
if [ -z "${PYTHON:-}" ] && command -v python3.12 >/dev/null; then py=python3.12; fi
lean_home=
quick=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        --quick) quick=yes; shift ;;
        --crosshair) shift ;; # Kept for previous installer commands.
        --lean-home)
            [ "$#" -ge 2 ] || { echo "Missing trusted Lean 4.24.0 directory" >&2; exit 2; }
            [ -z "$lean_home" ] || { echo "Supply one Lean installation" >&2; exit 2; }
            lean_home=$2
            case "$lean_home" in /*) ;; *) echo "Use an absolute Lean installation path" >&2; exit 2 ;; esac
            [ -x "$lean_home/bin/lean" ] || { echo "Missing Lean executable" >&2; exit 2; }
            case "$("$lean_home/bin/lean" --version)" in
                "Lean (version 4.24.0,"*) ;;
                *) echo "Expected Lean 4.24.0" >&2; exit 2 ;;
            esac
            shift 2 ;;
        *) echo "Usage: sh install.sh [--quick] [--lean-home /absolute/path/to/lean-4.24.0]" >&2; exit 2 ;;
    esac
done
"$py" -c 'import sys; sys.exit("Use Python 3.10 or later (3.12 recommended)") if sys.version_info<(3,10) else None'
if [ -n "$lean_home" ] && { [ -e .venv/anyproof-lean ] || [ -L .venv/anyproof-lean ]; }; then
    [ .venv/anyproof-lean -ef "$lean_home" ] || { echo "Existing Lean installation differs. No replacement made." >&2; exit 2; }
fi
if [ ! -x .venv/bin/python ]; then "$py" -m venv .venv; fi
# requirements.lock holds the tested versions with their checksums. Some of them need Python 3.11, so 3.10 takes the ranges.
if .venv/bin/python -I -c 'import sys; sys.exit(sys.version_info < (3, 11))'; then
    .venv/bin/python -I -m pip install --require-hashes --only-binary :all: -r requirements.lock
else
    echo "Python 3.10: installing without the pinned checksums"
    .venv/bin/python -I -m pip install -r requirements.txt -r optional.txt
fi
.venv/bin/python -I -m pip check
if [ -n "$lean_home" ] && [ ! -e .venv/anyproof-lean ]; then
    ln -s "$lean_home" .venv/anyproof-lean
fi
if [ -x .venv/anyproof-lean/bin/lean ]; then
    case "$(.venv/anyproof-lean/bin/lean --version)" in
        "Lean (version 4.24.0,"*) ;;
        *) echo "Expected Lean 4.24.0 in this installation" >&2; exit 2 ;;
    esac
    if [ "$quick" = yes ]; then
        sh ap.sh doctor --proof
    fi
else
    [ -z "$lean_home" ] || { echo "Requested Lean executable unavailable" >&2; exit 2; }
    echo "Lean unavailable. Kernel proofs will be withheld. Supply --lean-home for certification." >&2
fi
if [ "$quick" = yes ]; then
    echo "Dependencies checked. Full regression suite omitted in quick mode."
    exit 0
fi
.venv/bin/python -I -m unittest discover -s tests -v
echo "Installed. Run sh ap.sh demo or sh ap.sh vc --help."
