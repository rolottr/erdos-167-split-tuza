"""Summarize only completed waves, checking counts and independently replaying each hit."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import time

folder = Path("logs") / sys.argv[1]
cfg = json.loads((folder / "complete.json").read_text())
records = []
totals = Counter()
for i in range(cfg["shards"]):
    prefix = folder / f"{i:04d}"
    log = prefix.with_suffix(".log").read_text()
    assert log.endswith("exit=0\n")
    counts = dict(re.findall(r"(\w+)=(\d+)(?= |\n)", log))
    for k in ("inputs","discarded","nodes","hits_before_isomorphism"):
        totals[k] += int(counts[k])
    rows = prefix.with_suffix(".out").read_text().splitlines()
    assert int(counts["hits_before_isomorphism"]) == len(rows)
    records.extend(row.split() for row in rows)
if records:
    gs = "".join(g+"\n" for g,_,_ in records)
    canonical = subprocess.run(["nauty2_8_9/labelg","-q"],input=gs,text=True,
                               stdout=subprocess.PIPE,check=True).stdout.splitlines()
    assert len(canonical)==len(records)
    unique = sorted(set((g,int(r),int(d)) for g,(_,r,d) in zip(canonical,records)))
    gs = "".join(g+"\n" for g,_,_ in unique)
    replay = subprocess.run(["./reference"],input=gs,text=True,stdout=subprocess.PIPE,check=True)
    tested = [(g,int(r),int(d)) for g,r,d in (ln.split() for ln in replay.stdout.splitlines())]
    assert unique==tested
else:
    unique=[]
(folder / "unique.tsv").write_text("".join(f"{g}\t{r}\t{d}\n" for g,r,d in unique))
print(cfg,dict(totals),"histogram",sorted(Counter(d for _,_,d in unique).items()))
