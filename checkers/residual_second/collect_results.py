"""Preserve unaggregated run logs and summarize the completed shards of each wave."""
from collections import Counter
import json
from pathlib import Path
import re
import tarfile

root = Path("logs")
columns = ("inputs", "prefix_tests", "prefix_reject", "discarded", "nodes", "hits_before_isomorphism")
with (root / "wave_totals.tsv").open("w") as out:
    print("order", "wave", "fmin", "fmax", "threshold", "shards_done", "shards_total",
          "wall_seconds", *columns, "shard_seconds_sum", sep="\t", file=out)
    for folder in sorted(p for p in root.iterdir() if p.is_dir() and p.name.startswith("n")):
        logs = sorted(folder.glob("[0-9]*.log"))
        if not logs:
            continue
        totals = Counter()
        seconds = 0.0
        finished = 0
        for path in logs:
            content = path.read_text()
            if not content.endswith("exit=0\n"):
                continue
            finished += 1
            for key in columns:
                totals[key] += int(re.search(rf"\b{key}=(\d+)", content)[1])
            seconds += float(re.search(r"\bseconds=([\d.e+-]+)", content)[1])
        cmd = re.search(r"command=(.*)", logs[0].read_text())[1].split()
        _, n, first, last, shard, threshold, *_ = cmd
        nshards = int(shard.split("/")[1])
        complete = folder / "complete.json"
        wall = "partial"
        if complete.exists():
            assert finished == nshards
            wall = f'{json.loads(complete.read_text())["wall_seconds"]:.3f}'
        print(n, folder.name, first, last, threshold, finished, nshards, wall,
              *(totals[key] for key in columns), f"{seconds:.3f}", sep="\t", file=out)

table_names = {"complete", "complete.json", "unique.tsv", "exact.dat", "summary.tsv",
               "summary.txt", "exact8", "exact9", "independent8", "independent9",
               "bound9", "bound15", "from10", "from11"}
with tarfile.open("replication-logs.tar.gz", "w:gz", compresslevel=9) as tar:
    for path in sorted(root.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(root)
        wave_hit = (rel.parts[0].startswith("n") or rel.parts[0]=="intermediate") and path.suffix==".out" and path.stat().st_size>0
        if path.suffix in (".log",".count") or path.name in table_names or len(rel.parts)==1 or wave_hit:
            tar.add(path, arcname=str(rel))
