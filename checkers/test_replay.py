"""Lightweight tests of the replay harness. No graph enumeration."""

import csv
import io
import os
import shutil
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import replay_11_15 as replay
from residual_first import split15_replay


class ReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with (replay.RESIDUAL / "residual_restricted_shards.tsv").open() as f:
            cls.manifest = list(csv.DictReader(f, delimiter="\t"))
        cls.refs = replay.references(cls.manifest)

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
            output = io.StringIO()
            with redirect_stdout(output), self.assertRaises(error):
                split15_replay.check_batch(self.fake("check", script), self.root, 1,
                                           15, "high", [("0/128", {})])
            self.assertIn("15-high-0_128 exit=", output.getvalue())
            self.assertIn("hits ", output.getvalue())

    def test_missing_shard(self):
        with self.assertRaises(FileNotFoundError):
            replay.audit_replay(self.root, self.refs)

    def test_traversal_options_and_coverage(self):
        extra = {(n, label): opts for n, label, opts in replay.count_batches()}
        full = {(n, label): opts for n, label, opts in split15_replay.batches(self.manifest)}
        self.assertEqual(sum(map(len, full.values())), 144)
        self.assertEqual(sum(map(len, extra.values())), 6)
        self.assertEqual(set(full) | set(extra), set(replay.BATCHES))
        for n in (14, 15):
            three = dict(MIN_R=3, MAX_R=3, STRONG_FAIL_ONLY=1)
            self.assertEqual(full[n, "three"], [("", three)])
            self.assertEqual(extra[n, "three_counts"], [("", dict(three, DEGREE_AVERAGE=1))])
            self.assertNotIn(f"{n}-three-", self.refs)
            self.assertIn(f"{n}-three_counts-", self.refs)
            self.assertEqual(full[n, "low"][0][1]["MAX_R"], 2)
        for i, (res, opts) in enumerate(extra[14, "high_counts"]):
            self.assertEqual(res, f"{i}/4")
            self.assertEqual(opts, dict(WEAK_ONLY=1, MIN_R=4, PARTIAL_BUDGET=200))
            self.assertNotIn(f"14-high-{i}_4", self.refs)
            self.assertIn(f"14-high_counts-{i}_4", self.refs)
        for n, count in ((14, 4), (15, 128)):
            high = dict(full[n, "high"])
            weak = dict(WEAK_ONLY=1, MIN_R=4, PREVIOUS_WEAK=1, DEGREE_AVERAGE=1,
                        WATER=1, MATCH_EXTENSION=1, PARTIAL_BUDGET=100)
            for i in range(count):
                want = dict(weak, PARENT_CERT=1) if n == 15 and i >= 25 else weak
                self.assertEqual(high[f"{i}/{count}"], want)

    def test_manifest_integrity(self):
        target = self.refs["15-high-25_128"]
        others = [r for r in self.manifest if r is not target]
        for bad in (others, self.manifest + [target], others + [dict(target, precache="0")],
                    others + [dict(target, hits="1")]):
            with self.assertRaises(ValueError):
                replay.references(bad)

    def test_original_traces(self):
        log = self.root / "fixture.log"
        for name, row in self.refs.items():
            n = int(row["n"])
            trace = "".join(f"level {i} {row[f'visit_{i}']} {row[f'pass_{i}']}\n"
                            for i in range(9, n + 1) if int(row[f"visit_{i}"]))
            log.write_text(trace + "hits 0\n")
            total = sum(int(row[f"visit_{i}"]) for i in range(9, n + 1))
            self.assertEqual(replay.check_log(log, n, 0, row), total, name)
        # A zero-hit log from the default driver must still fail the TSV comparison.
        log.write_text("level 9 70656 6583\nhits 0\n")
        with self.assertRaisesRegex(ValueError, r"level 9 .*expected .*13795, 247"):
            replay.check_log(log, 14, 0, self.refs["14-three_counts-"])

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
