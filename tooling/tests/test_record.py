"""The run recorder: manifest contents, script copies, status files and exit status."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "tooling/bin/record.sh"


def record(outdir: Path, *command: str, name: str = "run", extra: tuple = ()):
    return subprocess.run(
        [str(RECORD), "-g", "2", "-n", name, *extra, str(outdir), "--", *command],
        capture_output=True,
        text=True,
        check=False,
    )


class RecordTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.dir = Path(self.tmp.name)
        self.script = self.dir / "probe.py"
        self.script.write_text(
            "import sys\nprint('out', *sys.argv[1:])\nsys.exit(int(sys.argv[1]))\n"
        )

    def test_success_writes_manifest_log_and_done(self):
        out = self.dir / "out"
        result = record(out, sys.executable, str(self.script), "0")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("out 0", result.stdout)
        manifest = json.loads((out / "run.manifest.json").read_text())
        for key in ["command", "started", "finished", "seconds", "git", "scripts", "memory_cap"]:
            self.assertIn(key, manifest)
        self.assertEqual(manifest["exit_status"], 0)
        self.assertIsInstance(manifest["peak_rss_mb"], float)
        self.assertEqual(len(manifest["git"]["revision"]), 40)
        self.assertIn("out 0", (out / "run.log").read_text())
        self.assertTrue((out / "run.DONE").is_file())
        self.assertFalse((out / "run.RUNNING").exists())

    def test_script_outside_the_repository_is_copied_and_hashed(self):
        out = self.dir / "out"
        record(out, sys.executable, str(self.script), "0")
        entry = json.loads((out / "run.manifest.json").read_text())["scripts"][0]
        copy = out / entry["copied_to"]
        self.assertEqual(copy.read_text(), self.script.read_text())
        self.assertEqual(len(entry["sha256"]), 64)
        self.assertFalse(entry["committed"])

    def test_failure_keeps_the_exit_status(self):
        out = self.dir / "out"
        result = record(out, sys.executable, str(self.script), "3", name="bad")
        self.assertEqual(result.returncode, 3)
        self.assertEqual(json.loads((out / "bad.manifest.json").read_text())["exit_status"], 3)
        self.assertTrue((out / "bad.FAILED").is_file())

    def test_an_existing_manifest_is_not_overwritten(self):
        out = self.dir / "out"
        record(out, sys.executable, str(self.script), "0")
        again = record(out, sys.executable, str(self.script), "0")
        self.assertNotEqual(again.returncode, 0)
        self.assertIn("exists", again.stderr)
        forced = record(out, sys.executable, str(self.script), "0", extra=("-f",))
        self.assertEqual(forced.returncode, 0, forced.stderr)

    def test_status_files_are_ignored_by_git(self):
        ignore = (ROOT / "tables/.gitignore").read_text().split()
        for status in ["*.RUNNING", "*.DONE", "*.FAILED"]:
            self.assertIn(status, ignore)


if __name__ == "__main__":
    unittest.main()
