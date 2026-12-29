# Missing even values and first odd occurrences in OEIS A393562

**26 December 2026** · Maintained by [@sendtolele123-hub](https://github.com/sendtolele123-hub) · Lean 4.28.0

This repository addresses a question of Hugo Pfoertner in [A393700](https://oeis.org/A393700) about the values omitted by the lattice-square count [A393562](https://oeis.org/A393562). It also gives a formula for [A393699](https://oeis.org/A393699). The [mathematical note](PROOF.md) contains the arguments and points to the corresponding Lean theorems.

For radius squared $n$, write $A(n)$ for the number of first-quadrant unit lattice squares having a vertex strictly inside the circle and another strictly outside it.

![Green squares have vertices strictly on opposite sides of the circle. Five, four and five cells count at squared radii seven, eight and nine.](squares.svg)

**Why can the count go down as the circle grows?** At $n=8$ the arc goes through $(2,2)$, marked in orange. The square below and to the left of that point has no vertex strictly outside the circle. The one above and to the right has none strictly inside. Neither counts at this radius. The two other squares touching the point still straddle the arc.

**中文导读**　绿色方格各有顶点严格落在圆内和圆外。半径平方从 7 增到 8，再增到 9，方格数却从 5 降到 4 又回到 5。关键在于橙色顶点恰好落在圆周上，不能算作圆内或圆外。下文给出遗漏偶数的有限判定方法和奇数首次出现的位置。

## Results

* **Even values.** To decide whether $2m$ occurs, it suffices to test $n=2k^2$ for $1\le k\le m$. In particular, 6 never occurs.
* **Missing values.** Among $2,4,\ldots,2M$, the lower limit of the missing fraction is at least $1-1/\sqrt{2}$. The proof gives an explicit threshold for every rational below this constant. The existence or exact value of a limiting density is left open.
* **Odd values.** Every odd integer greater than 1 occurs at least twice. The first index giving 1 is 1. For $m\ge1$, the first index giving $2m+1$ is $m^2+2$, increased by 1 exactly when $m^2+2$ is a sum of two positive squares.

The [extended table](data/a393700-1000.txt) lists **half** the omitted even values. Its first 500 entries agree with Pfoertner's table. Entry 1000 is 2319, corresponding to the missing value 4638.

## Reproduce

For the data checks alone, run `python3 check_data.py` with Python 3.9 or later. This compares the recorded prefixes and recomputes the extended table offline.

Use Lean **4.28.0** and its standard library. The scripts do not fetch dependencies. With that toolchain already available, run the following commands from this directory.

```sh
sh verify.sh
python3 check_data.py --lean "$(ls -dt .lean-check.*/ | head -n 1)first-values.txt"
```

The first command compiles the seven proof modules in dependency order, prints their axiom dependencies, runs [Rows.lean](Rows.lean) and ends with `PASS`. Each run uses a new local build directory. To select a particular installation, set `LEAN_BIN` to the absolute path of its Lean executable. The optional second command uses Python 3.9 or later and the standard library. See the [reference run](VERIFICATION.txt).

For a direct comparison with the OEIS, put the [A393562](https://oeis.org/A393562/b393562.txt), [A393699](https://oeis.org/A393699/b393699.txt) and [A393700](https://oeis.org/A393700/b393700.txt) b-files in a directory and pass its path to `python3 check_data.py --official DIRECTORY`. Keep the original filenames. The check compares the prefixes available on 26 December 2026, with comments removed and each data row normalized to two decimal integers separated by one space and followed by LF. SHA-256 digests of these prefixes are embedded in the script. It also enumerates cells by rows independently of Lean's binary search.

| Result | Source and main declaration |
|---|---|
| Geometric count, parity, finite search | [Circles.lean](Circles.lean) · `finite_test`, `gaps_spec` |
| Two occurrences of each odd value above 1 | [Odd.lean](Odd.lean) · `odd_twice` |
| Infinitely many even omissions | [Infinite.lean](Infinite.lean) · `arbitrarily_large_missing` |
| Exact row identity and first odd index | [First.lean](First.lean) · `total`, `first_index`, `firstExec_eq` |
| Boundary point bound | [Boundary.lean](Boundary.lean) · `sparse` |
| Explicit density bound and rational form of the liminf | [Density.lean](Density.lean) · `lower_density`, `liminf_cut` |
| All omissions through half-value 2319 | [CheckTable.lean](CheckTable.lean) · `table_iff`, `all_omitted` |

## Scope and attribution

The general theorems are checked by the Lean kernel with standard axioms only. The finite 1000-entry table uses `native_decide` and additionally trusts the Lean compiler. The first-index table comparison is computational evidence separate from the proof for arbitrary indices. The geometric definition formalized is the first-quadrant count. The fourfold symmetry relating it to the full lattice is explained in the note.

AI tools assisted with the mathematical arguments, formalization, verification scripts and exposition. This repository makes no claim of priority, editorial approval, peer review or human verification on behalf of an OEIS contributor.

The three sequences and the original b-files are due to Hugo Pfoertner in [The On-Line Encyclopedia of Integer Sequences](https://oeis.org/). The adapted A393700 table, including the copy embedded in CheckTable.lean, retains [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Rows 1–500 were reformatted and verified, and rows 501–1000 were computed here. See the [OEIS data terms](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement).
