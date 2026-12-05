#!/usr/bin/env bash
# Run a computation under the memory cap and record how its results were made: the command,
# the revision, script hashes and the exit status in OUTDIR/NAME.manifest.json, the output in
# OUTDIR/NAME.log. See tooling/record.py.
#
#   tooling/bin/record.sh [-g GB] [-T] [-n NAME] [-f] OUTDIR -- command [args...]
set -euo pipefail
exec python3 "$(dirname -- "${BASH_SOURCE[0]}")/../record.py" "$@"
