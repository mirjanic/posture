#!/usr/bin/env python3
"""Run a computation under the memory cap and record how its results were made.

    tooling/bin/record.sh [-g GB] [-T] [-n NAME] [-f] OUTDIR -- command [args...]

Before the command starts, OUTDIR/NAME.manifest.json records the command, the working
directory, the git revision with a dirty flag, the SHA-256 of every script named on the
command line and of uv.lock, and the memory cap. A script outside the repository (a session
scratchpad, /tmp) is first copied to OUTDIR/NAME.src/, so the result keeps its source when
the temporary copy is gone. OUTDIR/NAME.RUNNING holds the process id while the command runs.

The command runs under tooling/bin/capped.sh with its output shown and copied to
OUTDIR/NAME.log. Afterwards the manifest gains the exit status, the wall time and the peak
resident memory of the largest process, and NAME.RUNNING is replaced by NAME.DONE or
NAME.FAILED. A NAME.RUNNING left behind marks a run that never finished, for example after
the machine restarted: `ls tables/*/*.RUNNING tables/*/*/*.RUNNING`.

The exit status is the command's own. NAME defaults to "run"; an existing manifest is not
overwritten without -f.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import resource
import shlex
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CAPPED = ROOT / "tooling/bin/capped.sh"
SCRIPT_SUFFIXES = {".py", ".sh", ".jl", ".sage", ".lean", ".m", ".gp"}


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def now() -> str:
    return dt.datetime.now().astimezone().isoformat(timespec="seconds")


def git(*args: str) -> str | None:
    result = subprocess.run(
        ["git", "-C", str(ROOT), *args], capture_output=True, text=True, check=False
    )
    return result.stdout.strip() if result.returncode == 0 else None


def inside(path: Path, root: Path) -> bool:
    try:
        path.resolve().relative_to(root.resolve())
    except ValueError:
        return False
    return True


def scripts_in(command: list[str], cwd: Path) -> list[Path]:
    """Existing script files named on the command line, in order and without repeats."""
    found: list[Path] = []
    for token in command:
        candidate = (cwd / token) if not os.path.isabs(token) else Path(token)
        if candidate.suffix in SCRIPT_SUFFIXES and candidate.is_file():
            resolved = candidate.resolve()
            if resolved not in found:
                found.append(resolved)
    return found


def describe_scripts(scripts: list[Path], outdir: Path, name: str) -> list[dict]:
    entries = []
    for script in scripts:
        entry: dict = {"sha256": sha256(script)}
        if inside(script, ROOT):
            entry["path"] = str(script.relative_to(ROOT.resolve()))
            status = git("status", "--porcelain", "--", entry["path"])
            entry["committed"] = status == ""
        else:
            copy = outdir / f"{name}.src" / script.name
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(script, copy)
            entry["path"] = str(script)
            entry["copied_to"] = os.path.relpath(copy, outdir)  # relative to the manifest
            entry["committed"] = False
        entries.append(entry)
    return entries


def write_json(path: Path, data: dict) -> None:
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    tmp.replace(path)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__.splitlines()[0],
        usage="record.sh [-g GB] [-T] [-n NAME] [-f] OUTDIR -- command [args...]",
    )
    parser.add_argument("-g", type=int, default=int(os.environ.get("MM_MEMORY_GB", "7")))
    parser.add_argument("-T", action="store_true", help="process-tree cap only (Lean)")
    parser.add_argument("-n", default="run", help="name of this run inside OUTDIR")
    parser.add_argument("-f", action="store_true", help="overwrite an existing manifest")
    parser.add_argument("outdir", type=Path)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args(argv)
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        parser.error("no command given after OUTDIR --")
    if "/" in args.n or not args.n:
        parser.error("NAME must be a plain file name")

    cwd = Path.cwd()
    outdir = args.outdir if args.outdir.is_absolute() else cwd / args.outdir
    outdir.mkdir(parents=True, exist_ok=True)
    manifest_path = outdir / f"{args.n}.manifest.json"
    if manifest_path.exists() and not args.f:
        parser.error(f"{manifest_path} exists; choose another -n NAME or pass -f")
    for stale in ("RUNNING", "DONE", "FAILED"):
        (outdir / f"{args.n}.{stale}").unlink(missing_ok=True)

    lock = ROOT / "uv.lock"
    manifest = {
        "command": command,
        "shell": shlex.join(command),
        "cwd": os.path.relpath(cwd, ROOT) if inside(cwd, ROOT) else str(cwd),
        "started": now(),
        "git": {
            "revision": git("rev-parse", "HEAD"),
            "branch": git("branch", "--show-current"),
            "dirty": bool(git("status", "--porcelain", "--untracked-files=no")),
        },
        "scripts": describe_scripts(scripts_in(command, cwd), outdir, args.n),
        "uv_lock_sha256": sha256(lock) if lock.is_file() else None,
        "memory_cap": {"gigabytes": args.g, "tree_only": args.T},
        "recorder": "tooling/record.py",
    }
    write_json(manifest_path, manifest)
    running = outdir / f"{args.n}.RUNNING"
    running.write_text(f"pid {os.getpid()}\nstarted {manifest['started']}\n{manifest['shell']}\n")

    capped = [str(CAPPED), "-g", str(args.g), *(["-T"] if args.T else []), *command]
    start = time.monotonic()
    with (outdir / f"{args.n}.log").open("wb") as log:
        process = subprocess.Popen(capped, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert process.stdout is not None
        for chunk in iter(lambda: process.stdout.read1(1 << 16), b""):
            sys.stdout.buffer.write(chunk)
            sys.stdout.buffer.flush()
            log.write(chunk)
        status = process.wait()

    peak_kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    manifest.update(
        finished=now(),
        seconds=round(time.monotonic() - start, 3),
        exit_status=status,
        peak_rss_mb=round(peak_kib / 1024, 1),
    )
    write_json(manifest_path, manifest)
    outcome = "DONE" if status == 0 else "FAILED"
    (outdir / f"{args.n}.{outcome}").write_text(f"exit {status}\nfinished {manifest['finished']}\n")
    running.unlink(missing_ok=True)
    return status


if __name__ == "__main__":
    sys.exit(main())
