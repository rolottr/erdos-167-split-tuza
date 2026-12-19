"""Build from a fresh checkout and replay the computational part of split Tuza."""

import csv
import os
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESIDUAL = HERE / "residual_first"
BATCHES = {
    (12, "near"): (4, 21), (13, "near"): (4, 17),
    (14, "low"): (1, 0), (14, "three"): (1, 0), (14, "high"): (4, 0),
    (15, "low"): (1, 0), (15, "three"): (1, 0), (15, "high"): (128, 0),
}
DENSE = {
    "geng_callback_checker": "callback checker k=11: generated=509498932 dense=509498932 "
                             "positive_tight=5 zero_tight=6 violations=0",
    "graph6_checker": "graph6 checker k=11: dense=509498932 violations=0 tight=11 "
                      "tight_nonzero=5 max_tau_bip=25 streams=sha256 match",
    "census_checker": "census checker k=11: dense=509498932 violations=0 tight_positive=5 "
                      "outputs identical to results/slices.json",
}


def run(*args, expected=()):
    print("+", shlex.join(map(str, args)), flush=True)
    result = subprocess.run(args, text=True, stdout=subprocess.PIPE if expected else None)
    if expected:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    for message in expected:
        if result.stdout.count(message) != 1:
            raise ValueError(f"missing or repeated result: {message}")


def check_log(log, n, hits, reference):
    lines = log.read_text().splitlines()
    if not lines or lines[-1] != f"hits {hits}":
        raise ValueError(f"missing or inconsistent hit count: {log}")
    levels = {}
    for line in lines[:-1]:
        if line in ("multiple inherited witnesses enabled", "parent certificates enabled"):
            continue
        if not line.startswith("level "):
            raise ValueError(f"{log}: {line}")
        level, visits, passed = map(int, line.split()[1:])
        if not (1 <= level <= n and visits > 0 and 0 <= passed <= visits) or level in levels:
            raise ValueError(f"{log}: invalid {line}")
        levels[level] = visits, passed
    if max(levels, default=0) < 5 or levels.get(n, (0, 0))[1] != hits:
        raise ValueError(f"incomplete traversal: {log}")
    if reference:
        for i in range(9, n + 1):
            want = int(reference[f"visit_{i}"]), int(reference[f"pass_{i}"])
            if levels.get(i, (0, 0)) != want:
                raise ValueError(f"{log}: level {i} got {levels.get(i)}, expected {want}")
    visits = sum(v for v, _ in levels.values())
    print(f"{log.stem}: hits={hits} visits={visits}")
    return visits


def audit_replay(out):
    with (RESIDUAL / "residual_restricted_shards.tsv").open() as f:
        manifest = list(csv.DictReader(f, delimiter="\t"))
    summary = []
    for (n, label), (count, expected) in BATCHES.items():
        visits = hits = 0
        scores = []
        for i in range(count):
            name = f"{n}-{label}-" + (f"{i}_{count}" if count > 1 else "")
            records = (out / (name + ".g6")).read_text().splitlines()
            if label == "near":
                for line in records:
                    _, order, m, b, r, _ = line.split()
                    score = int(m) - int(r)
                    if int(order) != n or int(b) <= 2 * int(r) or 4 * score > n * (n - 1):
                        raise ValueError(f"{name}: unexpected record {line}")
                    scores.append(score)
            reference = None
            if label in ("three", "high"):
                bound, r = ("strong", "3") if label == "three" else ("weak", "4")
                reference, = (row for row in manifest if row["bound"] == bound
                              and int(row["n"]) == n and row["r_min"] == r
                              and int(row["residue"]) == i and int(row["modulus"]) == count)
            visits += check_log(out / (name + ".log"), n, len(records), reference)
            hits += len(records)
        if hits != expected:
            raise ValueError(f"{n} {label}: {hits} hits, expected {expected}")
        coverage = {"low": "r ≤ 2", "three": "r = 3", "high": "r ≥ 4", "near": "all r"}[label]
        if label == "near":
            if max(scores) != {12: 31, 13: 37}[n]:
                raise ValueError(f"unexpected maximum at order {n}")
            coverage += f", max m-r = {max(scores)}"
        summary.append(f"R({n}) ({coverage}): {count}/{count} runs, {visits:,} callback visits, "
                       f"{hits} records, 0 residual violations")
    return summary


def main():
    os.chdir(HERE)
    sha = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    print(f"Source {sha}", flush=True)
    if (HERE / "nauty2_8_9").exists():
        sys.exit("Use a fresh checkout without a prebuilt nauty directory")
    for key in list(os.environ):
        if key.startswith(("A167_", "DBTL_")):
            del os.environ[key]
    if "NAUTY_TARBALL" not in os.environ:
        run("curl", "--retry", "4", "-fsSL", "https://pallini.di.uniroma1.it/nauty2_8_9.tar.gz",
            "-o", "nauty2_8_9.tar.gz")
    run("./fetch_nauty.sh")
    run("make", "-C", "nauty2_8_9", "labelg")
    for checker in (*DENSE, "residual_first"):
        run(f"./{checker}/build.sh")
    run("./geng_callback_checker/controls.sh", expected=["callback checker controls OK"])
    run("./graph6_checker/controls.sh", expected=["graph6 checker controls OK"])
    run("./residual_first/controls.sh", expected=[
        "order 9: graphs=12 hits=12 residual_violations=0",
        "order 10: graphs=25 hits=25 residual_violations=0",
        "residual census controls OK",
    ])
    summary = [f"### Exhaustive checks outside Lean at `{sha}`", ""]
    for checker, counts in DENSE.items():
        run(f"./{checker}/run_order.sh", "11", "4", expected=[counts, "-> OK"])
        summary.append(f"- {counts}")
    with tempfile.TemporaryDirectory() as output:
        run(sys.executable, "-B", "residual_first/split15_replay.py",
            "residual_first/check", output, "--jobs", "4")
        summary.extend(f"- {line}" for line in audit_replay(Path(output)))
    report = "\n".join(summary) + "\n\nREPLAY_11_15_OK\n"
    print(report)
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            f.write(report)


if __name__ == "__main__":
    main()
