"""Offline integer cross-checks. Standard library, Python 3.9+.

Use --official DIR to compare directly to the three b-files from OEIS.
Use --lean FILE to additionally compare A393699 to the output of Rows.lean.
No network calls.
"""
from argparse import ArgumentParser
from hashlib import sha256
from math import isqrt
from pathlib import Path
import re

here = Path(__file__).resolve().parent
digest = {
    393562: "a3de17f10f0c5e83fd1fdc266b181827f6075a5d7173a6be2c5d2d56d1d655d0",
    393699: "1372ee3b70f39dd9598647a20d2f8e142271cf9b335106295fa17a17d84af52d",
    393700: "2f9914df6fb05bbff09853987ff458378d32cf54a7f066defa9d127d30ba12cc",
}


def read_table(path):
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip() and not line.startswith("#"):
            i, v = line.split()
            rows.append((int(i), int(v)))
    return rows


def require(condition, message):
    if not condition:
        raise ValueError(message)


def counts(n):
    # First-quadrant direct definition, by rows. Count possible lower left
    # corners and subtract cells whose upper right corner is inside or on.
    if n == 0:
        return 0
    result = 0
    for y in range(isqrt(n - 1) + 1):
        width = isqrt(n - 1 - y*y) + 1
        excluded = isqrt(max(0, n - (y+1)**2))
        result += width - excluded
    return result


def first(m):
    if m == 0:
        return 1
    n = m*m + 2
    for x in range(1, m+1):
        r = n - x*x
        if isqrt(r)**2 == r:
            return n + 1
    return n


def generate():
    answers = [counts(i) for i in range(10001)]
    beginnings = [first(m) for m in range(1201)]
    # This part uses the finite bound proved in Circles.lean.
    reached = {counts(2*k*k)//2 for k in range(1, 2320)}
    missing = [m for m in range(1, 2320) if m not in reached]
    require(len(missing) == 1000 and missing[-1] == 2319, "unexpected omissions")
    return {393562: list(enumerate(answers)), 393699: list(enumerate(beginnings)),
            393700: list(enumerate(missing, 1))}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--official", type=Path)
    parser.add_argument("--lean", type=Path)
    args = parser.parse_args()
    results = generate()
    for key, rows in results.items():
        sample = rows[:500] if key == 393700 else rows
        normalized = "".join(f"{i} {v}\n" for i, v in sample).encode("ascii")
        require(sha256(normalized).hexdigest() == digest[key], f"A{key} snapshot mismatch")
        if args.official:
            original = read_table(args.official / f"b{key}.txt")
            require(sample == original[:len(sample)], f"A{key} b-file mismatch")
        print(f"A{key}: {len(sample)} terms verified against the recorded digest")
    if args.lean:
        require(read_table(args.lean) == results[393699], "Lean first index mismatch")
        print("A393699: all 1201 executable Lean indices agree")
    ext = read_table(here / "data" / "a393700-1000.txt")
    require(ext == results[393700], "extended table mismatch")
    src = (here / "CheckTable.lean").read_text(encoding="utf-8")
    nums = src.split("def reference : List Nat :=", 1)[1].split("]", 1)[0]
    require(list(map(int, re.findall(r"\d+", nums))) == [x for i,x in ext],
            "Lean reference table mismatch")
    print("A393700: 1000 entries agree with CheckTable.lean and direct row counts")


if __name__ == "__main__":
    main()
