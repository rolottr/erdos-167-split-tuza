"""Run disjoint geng shards, persist each exit status before marking a wave complete."""
import argparse
import concurrent.futures
import json
import hashlib
import os
from pathlib import Path
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument("name")
for key in ("n", "fmin", "fmax", "threshold", "shards"):
    parser.add_argument(key, type=int)
parser.add_argument("--workers", type=int, default=6)
args = parser.parse_args()
folder = Path("logs") / args.name
folder.mkdir(parents=True, exist_ok=True)
start = time.time()
exe_sha256 = hashlib.sha256(Path("./run").read_bytes()).hexdigest()
environment = {k:os.environ[k] for k in ("RESIDUAL_GATE","RESIDUAL_MAX_SCORE") if k in os.environ}

def shard(i):
    cmd = ["./run", str(args.n), str(args.fmin), str(args.fmax),
           f"{i}/{args.shards}", str(args.threshold), "0", "0", "35"]
    prefix = folder / f"{i:04d}"
    with prefix.with_suffix(".out").open("w") as out, prefix.with_suffix(".log").open("w") as log:
        print("binary_sha256="+exe_sha256, "environment="+json.dumps(environment,sort_keys=True), file=log)
        print("command=" + " ".join(cmd), file=log, flush=True)
        status = subprocess.run(cmd, stdout=out, stderr=log)
        print(f"exit={status.returncode}", file=log)
    status.check_returncode()

with concurrent.futures.ThreadPoolExecutor(args.workers) as pool:
    list(pool.map(shard, range(args.shards)))
result = dict(vars(args), binary_sha256=exe_sha256, environment=environment, start_utc_epoch=start, wall_seconds=time.time()-start)
(folder / "complete.json").write_text(json.dumps(result, indent=2) + "\n")
print(result, flush=True)
with (folder / "summary.txt").open("w") as out:
    subprocess.run(["python3","src/summarize.py",args.name],stdout=out,check=True)
