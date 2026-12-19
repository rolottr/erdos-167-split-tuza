"""Replay the computational extension at 12–15 using a built nauty callback."""

import argparse
import csv
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from time import monotonic

HERE = Path(__file__).resolve().parent
BASE = {"DEGREE_AVERAGE": 1, "MATCH_EXTENSION": 1, "WATER": 1, "PARTIAL_BUDGET": 100}


def check_batch(binary, output, jobs, n, label, options, validate=None):
    started = monotonic()

    def run(item):
        residue, opts = item
        name = f"{n}-{label}-{residue.replace('/', '_')}"
        env = {k: v for k, v in os.environ.items() if not k.startswith("A167_")}
        env.update({f"A167_{k}": str(v) for k, v in opts.items()})
        args = [binary, "-q", str(n)]
        if residue:
            args.append(residue)
        flags = " ".join(f"A167_{k}={v}" for k, v in opts.items())
        print(f"{name}: {flags} {' '.join(map(str, args))}", flush=True)
        result = subprocess.run(
            args, env=env, capture_output=True, text=True
        )
        print(f"{name} exit={result.returncode}\n{result.stderr}{result.stdout}", flush=True)
        result.check_returncode()
        (output / (name + ".log")).write_text(result.stderr)
        (output / (name + ".g6")).write_text(result.stdout)
        rows = [line.split() for line in result.stdout.splitlines()]
        hits = re.search(r"^hits (\d+)$", result.stderr, re.MULTILINE)
        if not hits or int(hits[1]) != len(rows):
            raise ValueError(f"incomplete output: {name}")
        if validate:
            validate(name, output / (name + ".log"), rows)
        return rows

    with ThreadPoolExecutor(jobs) as pool:
        futures = [pool.submit(run, item) for item in options]
        try:
            rows = [row for future in as_completed(futures) for row in future.result()]
        finally:
            for future in futures:
                future.cancel()
    if label == "near":
        expected = [
            line.split()[:6]
            for line in (HERE / "residual_near_extremals.txt").read_text().splitlines()
            if int(line.split()[1]) == n
        ]
        if sorted(expected) != sorted(rows):
            raise ValueError(f"different near-extremal list at {n}")
        if any(2 * (int(row[2]) - int(row[4])) > n * (n - 1) // 2 for row in rows):
            raise ValueError(f"residual counterexample at {n}")
    elif rows:
        raise ValueError(f"counterexample in {n}-{label}: {rows[0]}")
    print(n, label, len(rows), f"{monotonic() - started:.2f} wall seconds", flush=True)


def batches(shards, missing_only=False):
    if not missing_only:
        for n in (12, 13):
            yield n, "near", [(f"{i}/4", {}) for i in range(4)]
    for n in (14, 15):
        weak = dict(BASE, WEAK_ONLY=1, PREVIOUS_WEAK=1)
        low = dict(weak, MAX_R=2, PARENT_CERT=1, CACHE_FROM=9, INHERIT=1)
        yield n, "low", [("", low)]
        if missing_only:
            continue
        three = {"MIN_R": 3, "MAX_R": 3, "STRONG_FAIL_ONLY": 1}
        yield n, "three", [("", three)]
        high = []
        for row in shards:
            if row["bound"] == "weak" and int(row["n"]) == n and row["r_min"] == "4":
                opts = dict(weak, MIN_R=4)
                if int(row["precache"]):
                    opts["PARENT_CERT"] = 1
                high.append((f"{row['residue']}/{row['modulus']}", opts))
        modulus = 4 if n == 14 else 128
        if len(high) != modulus or {s for s, _ in high} != {f"{i}/{modulus}" for i in range(modulus)}:
            raise ValueError(f"incomplete shard manifest at order {n}")
        yield n, "high", high


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument(
        "--missing-only",
        action="store_true",
        help="assume the prior results, replay only the new r<=2 slices",
    )
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    binary = args.binary.resolve()
    with (HERE / "residual_restricted_shards.tsv").open() as f:
        shards = list(csv.DictReader(f, delimiter="\t"))
    for n, label, options in batches(shards, args.missing_only):
        check_batch(binary, args.output, args.jobs, n, label, options)


if __name__ == "__main__":
    main()
