"""Generate and merge complete small-order parameter tables."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import time

n, shards = map(int, sys.argv[1:])
folder = Path("logs/envelope") / f"base{n}"
folder.mkdir(parents=True, exist_ok=True)
start = time.time()

def run(i):
    cmd = ["./run", "--cells", str(n), f"{i}/{shards}"]
    with (folder/f"{i:04d}.dat").open("w") as out, (folder/f"{i:04d}.log").open("w") as log:
        print("command="+" ".join(cmd), file=log, flush=True)
        subprocess.run(cmd, stdout=out, stderr=log, check=True)
        print("exit=0",file=log)

with ThreadPoolExecutor(6) as pool:
    list(pool.map(run, range(shards)))
best = {}
for i in range(shards):
    for line in (folder/f"{i:04d}.dat").read_text().splitlines():
        *key,b = map(int,line.split())
        key=tuple(key)
        best[key] = max(b,best.get(key,-1))
with (folder/"exact.dat").open("w") as out:
    for key,b in sorted(best.items()):
        print(*key,b,file=out)
(folder/"complete").write_text(f"shards={shards} seconds={time.time()-start}\n")
