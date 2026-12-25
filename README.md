# Not every finite octal game is ultimately periodic

Adam Henriksson

[Preprint](paper.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

Guy asked whether the nim-sequence of every octal game with finitely many nonzero digits is ultimately periodic. The answer is negative even when the nim-values are bounded and the losing positions are ultimately periodic.

Put $P=2^{72}$. The game has $d_0=0$ and $g(n)<P+2^{20}$ for every $n$. For $n\geq 10P$, the losing heap sizes are exactly the multiples of $P$. For every positive integer $z$,

$$
g\bigl((10000z-1000)P+1417\bigr)=P+797
\quad\Longleftrightarrow\quad z\in\{1,4,16,64,\ldots\}.
$$

The gaps between consecutive powers of four are unbounded. An eventual period of the nim-sequence would give an eventual period along this arithmetic progression.

## Main statements

| Declaration | Statement |
| --- | --- |
| `OctalGame.digit_counterexample` | Finitely many nonzero octal digits determine a nim-sequence with no eventual period. |
| `OctalGame.finite_octal_game` | The same digits and nim-sequence satisfy the mex recurrence, the uniform bound, the description of losing positions and the test for powers of four. |

The asymptotic estimate in Theorem 1 for the number of heap sizes with $g(n)\ne n\bmod P$ is proved in the paper only.

## Proof

[Grammar](OctalGame/Grammar.lean) implements the grammar of Jeż for powers of four. [Code](OctalGame/Code.lean) specifies the moves, and [Sequence](OctalGame/Sequence.lean) defines the proposed nim-values. [KernelPadding](OctalGame/KernelPadding.lean) completes the finite certificate check. [Verified](OctalGame/Verified.lean) proves the identification with the nim-sequence. [Digits](OctalGame/Digits.lean) expresses the moves using the three bits of each digit.

## Verification

The proof uses Lean 4.35.0 and its standard library. The results have not been independently reviewed.

```sh
python3 scripts/check.py
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](Challenge.lean) states the comparison targets independently. Its `sorry` placeholders mark the statements to be proved. [Solution.lean](Solution.lean) imports the proofs and prints their axiom dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

For the finite checks, the Lean program and the Python scripts can be run separately.

```sh
lake env lean --trust=0 Audit.lean
lake exe replay
python3 Supplement/verify.py
python3 Supplement/replay.py
```

Both implementations give 78,452 distinct split sizes. The last nonzero digit has index 136891954321577002810736641. The proof of the recurrence is independent of these programs.

On Linux with Bubblewrap available, `bash scripts/verify-comparator.sh` runs the local comparison. The [GitHub workflow](.github/workflows/preflight.yml) runs Palomar’s full preflight. See [Sources and attribution](NOTICE.md) for the original files and the changes to the proof library.

#### Preprint versions

[Zenodo v2](https://zenodo.org/records/25617982) · [Zenodo v1](https://zenodo.org/records/25122964)
