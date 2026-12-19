"""Lightweight tests of the replay harness. No graph enumeration."""

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

import replay_11_15 as replay
from residual_first import split15_replay


class ReplayTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def fake(self, name, script):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("#!/bin/sh\n" + script + "\n")
        path.chmod(0o755)
        return path

    def runner(self, folder, n, jobs):
        dest = self.root / folder
        dest.mkdir(exist_ok=True)
        for file in ("expected_counts.tsv", "expected_tau_hist.txt", f"{folder}/run_order.sh"):
            shutil.copy(replay.HERE / file, self.root / file)
        return subprocess.run([dest / "run_order.sh", str(n), str(jobs)],
                              capture_output=True, text=True, timeout=15)

    def test_graph6_failed_producer_with_correct_output(self):
        folder = "graph6_checker"
        hashes = Path(folder, "results", "SHA256_geng_streams.txt")
        (self.root / hashes).parent.mkdir(parents=True)
        shutil.copy(replay.HERE / hashes, self.root / hashes)
        self.fake(f"{folder}/dbtl_check", "cat >/dev/null\n"
                  "echo 'SUMMARY total_read=1 dense=1 violations=0 tight=1 tight_nonzero=0 max_tau_bip=0'\n"
                  "echo 'TAU_HIST 0:1'")
        for code in (0, 7):
            self.fake("nauty2_8_9/geng", f"echo A_\nexit {code}")
            result = self.runner(folder, 2, 1)
            self.assertEqual(result.returncode == 0, code == 0, result.stderr)

    def test_callback_failed_child_with_correct_totals(self):
        folder = "geng_callback_checker"
        for code in (0, 7):
            self.fake(f"{folder}/check",
                      'd=0\nif [ "$3" = 0/2 ]; then d=1; fi\n'
                      'echo "generated=1 dense=$d positive_tight=0 zero_tight=$d violations=0"\n'
                      f'if [ "$d" = 1 ]; then exit {code}; fi')
            result = self.runner(folder, 2, 2)
            self.assertEqual(result.returncode == 0, code == 0, result.stderr)

    def test_residual_failures(self):
        for script, error in [
            ("echo hits 0 >&2\nexit 7", subprocess.CalledProcessError),
            ("echo hits 1 >&2", ValueError),
            ("echo hits 1 >&2\necho counterexample", ValueError),
        ]:
            with self.assertRaises(error):
                split15_replay.check_batch(self.fake("check", script), self.root, 1,
                                           15, "high", [("0/128", {})])

    def test_missing_shard(self):
        with self.assertRaises(FileNotFoundError):
            replay.audit_replay(self.root)

    def test_bad_archive(self):
        fetch = self.root / "fetch_nauty.sh"
        shutil.copy(replay.HERE / fetch.name, fetch)
        archive = self.root / "nauty2_8_9.tar.gz"
        archive.write_text("invalid")
        result = subprocess.run([fetch], capture_output=True, text=True,
                                env=dict(os.environ, NAUTY_TARBALL=str(archive)))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("SHA-256 mismatch", result.stderr)

    def test_traversal_counts(self):
        log = self.root / "sample.log"
        reference = {"visit_9": "42", "pass_9": "0"}
        log.write_text("level 9 42 0\nhits 0\n")
        self.assertEqual(replay.check_log(log, 9, 0, reference), 42)
        for text in ("hits 0\n", "level 9 41 0\nhits 0\n", "level 9 42 0\nhits 1\n"):
            log.write_text(text)
            with self.assertRaises(ValueError):
                replay.check_log(log, 9, 0, reference)


if __name__ == "__main__":
    unittest.main()
