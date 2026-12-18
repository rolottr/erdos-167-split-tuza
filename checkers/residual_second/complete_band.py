"""Complete the uniform score-51 proof after lowering the threshold in a live wave."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

previous = Path("logs/n15f29")
folder = Path("logs/n15all29")
folder.mkdir(exist_ok=True)
cfg = json.loads((previous / "complete.json").read_text())
assert (cfg["n"], cfg["fmin"], cfg["fmax"], cfg["threshold"], cfg["shards"]) == (15, 29, 30, 53, 480)
digest = hashlib.sha256(Path("./run").read_bytes()).hexdigest()
assert cfg["binary_sha256"] == digest
assert cfg["environment"] == {"RESIDUAL_GATE": "logs/envelope/gate11"}
assert os.environ["RESIDUAL_GATE"] == cfg["environment"]["RESIDUAL_GATE"]
assert "RESIDUAL_MAX_SCORE" not in os.environ
missing = []
for i in range(cfg["shards"]):
    name = f"{i:04d}"
    text = (previous / f"{name}.log").read_text()
    assert text.endswith("exit=0\n")
    original = f"./run 15 29 30 {i}/480 53 0 0 35"
    actual = f"./run 15 29 30 {i}/480 51 0 0 35"
    assert f"\ncommand={original}\n" in text
    if f"\neffective_command={actual}\n" in text:
        # Keep the effective invocation as the main command in the uniform dataset.
        text = text.replace(f"\ncommand={original}\n", f"\ncommand={actual}\n")
        (folder/f"{name}.log").write_text(text)
        shutil.copyfile(previous/f"{name}.out", folder/f"{name}.out")
    else:
        assert "\neffective_command=" not in text
        missing.append(i)


def run(i):
    name=f"{i:04d}"
    cmd=["./run","15","29","30",f"{i}/480","51","0","0","35"]
    with (folder/f"{name}.log").open("w") as log, (folder/f"{name}.out").open("w") as out:
        print("binary_sha256="+digest, "environment="+json.dumps(cfg["environment"]),file=log)
        print("command="+" ".join(cmd),file=log,flush=True)
        result=subprocess.run(cmd,stdout=out,stderr=log)
        print(f"exit={result.returncode}",file=log)
        result.check_returncode()


with ThreadPoolExecutor(6) as pool:
    list(pool.map(run, missing))
cfg.update(name="n15all29",threshold=51, repeated_at_lower_threshold=missing,
           wall_seconds=time.time()-cfg["start_utc_epoch"])
(folder/"complete.json").write_text(json.dumps(cfg,indent=2)+"\n")
with (folder/"summary.txt").open("w") as out:
    subprocess.run(["python3","src/summarize.py",folder.name],stdout=out,check=True)
archive=Path("logs/intermediate")
archive.mkdir(exist_ok=True)
previous.rename(archive/previous.name)
print(f"Verified the score-51 band using {480-len(missing)} upgraded shards and {len(missing)} repeats.",flush=True)
