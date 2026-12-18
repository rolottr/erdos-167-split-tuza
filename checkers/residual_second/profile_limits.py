"""Extract admissible packing and remainder ranges from certified upper tables."""
from pathlib import Path

with Path("logs/profile_limits.tsv").open("w") as out:
    print("base\torder\ttest\tpacking\tmin_f\tmax_f", file=out)
    for base in (10,11):
        cells = [tuple(map(int, row.split())) for row in Path(f"logs/envelope/from{base}").read_text().splitlines()]
        for n in range(12,16):
            for name, threshold in (("W", n*(n-1)//4+1), ("S", (n-1)**2//4+2)):
                counts = {}
                for order,m,k,_,_,b in cells:
                    if order==n and b>2*k and m-k>=threshold:
                        counts.setdefault(k,[]).append(m-3*k)
                for k,edges in sorted(counts.items()):
                    print(base,n,name,k,min(edges),max(edges),sep="\t",file=out)
