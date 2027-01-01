# Equivalence of Weighted Pushdown Automata with Bounded Height Reversals

**Qian Peng and Peiwei Wu** · Version 1.1.1 · First released 2026-12-31

[Read the preprint](main.pdf) · [Zenodo collection](https://doi.org/10.5281/zenodo.25847955) · [Repository](https://github.com/zxcipo753/weighted-pushdown-automata-three-four-reversals-equivalence)

The [original release (v1 DOI 10.5281/zenodo.25847956)](https://doi.org/10.5281/zenodo.25847956) covered up to four reversals. Version 1.1.0 (`10.5281/zenodo.25854318`) extended decidability to every supplied finite bound; version 1.1.1 attaches the accompanying Lean 4 formalization archive (`weighted-pushdown-automata-bounded-height-reversals-lean4-v111.tar.gz`) without altering any numbered mathematical statement.

Qian Peng is the corresponding author. [Email Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

## Main result

Theorem A gives a single algorithm for deciding equivalence of two one-way weighted pushdown automata given any finite height-reversal bound $k \ge 0$. It works over every effective commutative field, in any characteristic. A reversal is a sign change after height-preserving moves have been deleted. Silent transitions and acceptance with symbols left on the stack are allowed. Each word must have finitely many successful runs before cancellation.

The proof uses a first-return decomposition with at most $\lceil k/2\rceil$ peaks. A split between excursions is unmarked, so the coefficient of a word sums over every possible cut. Theorem B decides zero for a hierarchy alternating linear grammar systems with closure under sums, products and inverses at nonzero constant terms. The proof reduces the verification of a finite collection of derivative identities to the preceding level.

The algorithm has no explicit complexity bound. The argument leaves unrestricted weighted and unambiguous context-free grammar equivalence open. The grammar $S \to e \mid aSbS$ illustrates why the hierarchy cannot cover every unambiguous series.

## Formalization

The accompanying Lean 4 archive `weighted-pushdown-automata-bounded-height-reversals-lean4-v111.tar.gz` (distributed separately under the MIT License for its original Lean 4 sources and verification scripts) formalizes all ten numbered results of the manuscript in Lean 4.35.0 against Mathlib, replayed independently and checked by Lean's kernel checker, `leanchecker-paranoid`, and `nanoda_bin` under the standard foundational axioms (`propext`, `Classical.choice`, and `Quot.sound`). Theorem A is formalized over finite machine encodings via the total decision procedure `WPDA.Stack.equivalent`. For Lemma 4, `WPDA.Direct.indexed_algebra` uses matrix representatives for fractions while `WPDA.Direct.indexed_division` is conditional on `Direct.MatrixModel` rather than constructing an abstract skew field of fractions inside Lean. Unnumbered remarks and `verify.py` remain outside Lean.

## Reading guide

| Location | Subject |
| --- | --- |
| Sections 1–2 | Cancellation on an unmarked cut, the two theorems and linear systems |
| Sections 3–5 | Matrix evaluations, inverse paths with separate gap variables and separation of families |
| Sections 6–8 | Returning to an earlier factor, linear growth and almost invariant subspaces |
| Section 9 | Certificates, lower-level tests and termination |
| Sections 10–11 | Reduction from machines, including the final increasing phase, and the open boundary |
| Section 12 | Worked certificate and scope of the computational checks |
| Appendix A | Word-column lemma, cyclic shifts and the nilpotent kernel |

## Reproduction

Run these commands in the release directory. Check the archived files before rebuilding. Recompilation can change the PDF timestamp and its digest.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -B -W error verify.py
tectonic --only-cached main.tex
```

The tests use only the Python standard library and require assertions. They run under Python 3.8 or later. The offline build requires Tectonic with the necessary resources cached. The bibliography and appendix are included in `main.tex`.

## What the program checks

The reported counts measure comparisons or loop iterations. A word can occur in several tests. Aggregating already paired split values and checking shift, unit, resolvent and scalar normalizations serve only as consistency checks. They add no independent evidence and are excluded from the comparison counts.

- Direct cut sums and a second recursion agree in 86,016 comparisons across all positive splits of two through seven peaks. For each of two widths and 21 splits, the program tests 2,047 words through length ten and one targeted word, which can repeat an earlier word.
- The right-residual test starts from the recursion for $Z$ and compares successive suffix updates with direct cut sums for $P(R_t Q)$, where $(R_t Q)(y)=Q(yt)$. A separate shifted-suffix test compares 15,841 entries using noncommuting matrices.
- For $T=bPP$, the letter system tests the forcing $TQ-TQa-T$ after a $b$ derivative and removal of the common prefix factor $PP$. It rejects omission of $-TQa$. The integer test keeps $PP$ and checks the full derivative through length nine. The center expansion of $1/(u+z)$ is checked by multiplication through degree seven, including the constant term.
- The inverse-path test compares all 1,023 binary words through length nine with the coefficients of $(1-X)^{-1}$. Each mutation suppresses one split only between two advancing inverse pieces. Both exterior rules remain active.

| Omitted internal split | Changed integer coefficients | Witnesses (original → mutated) |
| --- | ---: | --- |
| $(2,0)$ | 0 | No such internal split occurs |
| $(1,1)$ | 134 | `bb` 4 → 0 and `abbbab` 1 → 0, the latter also in characteristic two |
| $(0,2)$ | 44 | `abb` 1 → 2 |

- For a layered machine with two saved colors, direct paths and a first-return recursion agree on 91 tables. Traversing histories with stays and counting placements of stays both give 2,144,299 admissible history and bound pairs through length twelve.
- Symbolic examples use $\mathbb F_p(s)$ for $p=2,5,101$. At width one the restart constraints have rank six in each field, and all 63 continuations through length five agree on a surviving column. A separate zero certificate checks both coordinates under both letter updates.

The program checks these examples. It does not implement a general equivalence solver or verify the universal dimension bounds and termination proof.

## Release files and license

`main.tex` and `main.pdf` contain the preprint. `verify.py` is the standalone test suite. `CITATION.cff` describes the accompanying software and `.zenodo.json` describes the preprint. `SHA256SUMS.txt` lists digests of the six release files (`CITATION.cff`, `LICENSE`, `README.md`, `main.pdf`, `main.tex`, and `verify.py`). The manuscript and `verify.py` are distributed under [CC BY 4.0](LICENSE); the accompanying Lean 4 archive carries its own MIT License.

## AI Disclosure

Qian Peng and Peiwei Wu conceived the research program, formulated the algorithmic framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
