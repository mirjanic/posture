#!/usr/bin/env bash
# Run a command under a hard memory cap, so that a runaway numerical job fails by itself instead
# of taking down the whole WSL VM (16 GB here; an out-of-memory kill of the VM also wipes /tmp).
#
#   tooling/bin/capped.sh [-g GIGABYTES] [-T] command [args...]
#
# Two limits are applied. `ulimit -v` bounds the address space of each process, so Python raises
# MemoryError and can report where. A systemd user scope with MemoryMax bounds the resident
# memory of the whole process tree, which `ulimit` cannot do for parallel workers. The scope is
# skipped with a note when systemd-run is unavailable, for example inside a client sandbox.
#
# -T applies only the process-tree cap. Use it for Lean: importing Mathlib maps several
# gigabytes of address space without using that much memory, which `ulimit -v` would refuse.
# Without a scope -T has nothing to apply and refuses to run, unless MM_ALLOW_UNCAPPED=1 says
# the machine is disposable (a CI runner).
set -euo pipefail

usage() {
    printf 'usage: %s [-g GIGABYTES] [-T] command [args...]\n' "$0" >&2
    exit 2
}

gigabytes="${MM_MEMORY_GB:-7}"
tree_only=0
while getopts ":g:T" option; do
    case "$option" in
        g) gigabytes="$OPTARG" ;;
        T) tree_only=1 ;;
        *) usage ;;
    esac
done
shift $((OPTIND - 1))
if [[ $# -eq 0 || ! "$gigabytes" =~ ^[1-9][0-9]*$ ]]; then
    usage
fi

if [[ "$tree_only" -eq 0 ]]; then
    ulimit -v $((gigabytes * 1024 * 1024))
fi
if command -v systemd-run >/dev/null 2>&1 \
    && systemd-run --user --scope --quiet -p MemoryMax=64M true >/dev/null 2>&1; then
    exec systemd-run --user --scope --quiet \
        -p "MemoryMax=${gigabytes}G" -p MemorySwapMax=0 -- "$@"
fi
if [[ "$tree_only" -eq 1 && "${MM_ALLOW_UNCAPPED:-0}" != "1" ]]; then
    printf 'capped.sh: no systemd user scope here, so -T cannot cap this command; ' >&2
    printf 'set MM_ALLOW_UNCAPPED=1 to run it uncapped\n' >&2
    exit 1
fi
if [[ "$tree_only" -eq 1 ]]; then
    printf 'capped.sh: no systemd user scope here; running uncapped as allowed\n' >&2
    exec "$@"
fi
printf 'capped.sh: no systemd user scope here; only the per-process limit applies\n' >&2
exec "$@"
