# Sources and attribution

Adam Henriksson, [Not every finite octal game is ultimately periodic](paper.pdf), revised 25 December 2026.

The manuscript and the accompanying Lean development are available under [CC BY 4.0](LICENSE). The manuscript contains the references and the disclosure of AI assistance.

## Source material

The reference text is the revised PDF. The [source inventory](provenance/sources.tsv) records the source path and the SHA-256 digests of the original and submitted Lean files. The original [toolchain](provenance/original-lean-toolchain), [Lake configuration](provenance/original-lakefile.toml) and [manifest](provenance/original-lake-manifest.json) are retained for comparison.

| Reviewed input | SHA-256 |
| --- | --- |
| Not-Every-Finite-Octal-Game-Is-Ultimately-Periodic.pdf | `c2d68dd4982fe984928fac61dcc4652f253e3101e44aa7132a5e7c27922ff063` |
| Not-Every-Finite-Octal-Game-Is-Ultimately-Periodic.zip | `a07a6ce3601ca6ac5d1a87fd009dddf511185a2f5cc2b8439c86c832f6743727` |

## Changes for the comparison

The modular proof in `Lean` was updated from Lean 4.24.0 to Lean 4.35.0. The source files use module headers, public imports and exposed definitions. [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) provide the comparison interface. The port separates the arithmetic of block indices from the table lookups. The quotient and remainder calculation in Availability and the centre identity in Timing replace large arithmetic tactic calls. The second comparison target combines the verified results for a single digit sequence and its nim-sequence. The independent replays are kept separate from the proof.

The asymptotic estimate for the number of exceptional heap sizes in Theorem 1 is proved in the paper only. The count of distinct split sizes and the last nonzero digit are separate computations. Neither computation is a hypothesis of the compared theorems.
