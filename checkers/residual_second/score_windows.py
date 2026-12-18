"""After the weak tests, finish the two score values above each strong bound."""
import json
import os
from pathlib import Path
import subprocess

upper = [tuple(map(int, row.split())) for row in Path("logs/envelope/from11").read_text().splitlines()]
jobs = [
    (14, "n14strong", 0, 35, 720),
    (15, "n15strong34", 34, 42, 480),
    (15, "n15strong31", 31, 33, 480),
]
# The three low bands of the order-fifteen W run already used the strong threshold.
for name in ("n15all29","n15low27","n15low25"):
    cfg=json.loads(Path(f"logs/{name}/complete.json").read_text())
    assert cfg["threshold"]==51 and not cfg["environment"].get("RESIDUAL_MAX_SCORE")
assert not any(n==15 and b>2*k and m-k>=51 and m-3*k<25 for n,m,k,_,_,b in upper)
with Path("logs/score_windows.tsv").open("w", buffering=1) as manifest:
    print("order\tname\tinclusive_scores\tremainder_band\tpermitted_edge_counts", file=manifest)
    for n, name, first, last, shards in jobs:
        lower_score = (n-1)**2//4+2
        upper_score = n*(n-1)//4
        permitted = sorted({m-3*k for j,m,k,_,_,b in upper if j==n and b>2*k
                            and lower_score<=m-k<=upper_score and first<=m-3*k<=last})
        print(n,name,f"{lower_score}-{upper_score}",f"{first}-{last}",
              ",".join(map(str,permitted)),sep="\t",file=manifest)
        if permitted:
            subprocess.run(["python3","src/batch.py",name,str(n),str(permitted[0]),
                            str(permitted[-1]),str(lower_score),str(shards)],
                           env={**os.environ,"RESIDUAL_GATE":"logs/envelope/gate11",
                                "RESIDUAL_MAX_SCORE":str(upper_score)},check=True)
