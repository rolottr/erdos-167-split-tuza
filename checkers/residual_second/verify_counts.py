"""Count all unlabeled base graphs independently by vertex permutation cycle type."""
from collections import Counter
from math import factorial, gcd
from pathlib import Path
import re


def partitions(size, lower=1):
    if not size:
        yield ()
    for first in range(lower, size + 1):
        for rest in partitions(size - first, first):
            yield (first, *rest)


def unlabeled(n):
    total = 0
    for cycles in partitions(n):
        orbits = sum(length // 2 for length in cycles)
        orbits += sum(gcd(a, b) for i, a in enumerate(cycles) for b in cycles[i + 1:])
        centralizer = 1
        for length, repeats in Counter(cycles).items():
            centralizer *= length**repeats * factorial(repeats)
        total += (factorial(n) // centralizer) << orbits
    result, remainder = divmod(total, factorial(n))
    assert remainder == 0
    return result


for n in range(5, 12):
    if n <= 9:
        paths = [Path(f"logs/controls/n{n}.brute.log")]
    else:
        folder = Path(f"logs/envelope/base{n}")
        assert (folder / "complete").is_file()
        paths = list(folder.glob("*.log"))
    count = sum(int(re.search(r"inputs=(\d+)", path.read_text())[1]) for path in paths)
    expected = unlabeled(n)
    assert count == expected, (n, count, expected)
    print(n, count)
