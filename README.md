# Equivalence of Weighted Pushdown Automata with Bounded Height Reversals

**Qian Peng and Peiwei Wu** · Version 1.1.2 · First released 2026-12-31

[Manuscript](main.pdf) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25847955) · [Repository](https://github.com/zxcipo753/weighted-pushdown-automata-three-four-reversals-equivalence)

Qian Peng is the corresponding author. [Email Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

## Main result

Theorem A gives a single algorithm for deciding equivalence of two one-way weighted pushdown automata given any finite height-reversal bound $k \ge 0$. It works over every effective commutative field, in any characteristic. A reversal is a sign change after height-preserving moves have been deleted. Silent transitions and acceptance with symbols left on the stack are allowed. A finite-control guard can discard runs exceeding the bound. Alternatively, the bound can be promised for every successful run. In either interpretation each word, including the empty word, must have finitely many successful runs before cancellation. Zero-weight choices count, and parallel choices are distinct.

The proof uses a first-return decomposition with at most $\lceil k/2\rceil$ peaks. A split between excursions is unmarked, so the coefficient of a word sums over every possible cut. Theorem B decides zero for a hierarchy alternating linear grammar systems with closure under sums, products and inverses at nonzero constant terms. The proof reduces the verification of a finite collection of derivative identities to the preceding level.

The algorithm has no explicit complexity bound. The proof does not settle equivalence for unrestricted weighted or unambiguous context-free grammars. The grammar $S \to e \mid aSbS$ illustrates why the hierarchy cannot cover every unambiguous series.

## Formalization

The [accompanying Lean 4 archive](https://github.com/zxcipo753/weighted-pushdown-automata-three-four-reversals-equivalence/releases/download/v1.1.2/weighted-pushdown-automata-bounded-height-reversals-lean4-v112.tar.gz) (`weighted-pushdown-automata-bounded-height-reversals-lean4-v112.tar.gz`, **42,002,700 bytes**, SHA-256 `8ad7a36aa649143eb2e772e17c2fa9f3185b7fba266ff1a14a98a7b4dd87016c`) formalizes the ten numbered results using Lean 4.35.0 and Mathlib. The archive records two runs of Lean's kernel checker, `leanchecker-paranoid` and `nanoda_bin`. The reported axioms are confined to `propext`, `Classical.choice` and `Quot.sound`.

- For Theorem A, `WPDA.Stack.equivalent` is a total Boolean procedure on finite machine encodings. Its correctness theorems assume finite success and, for the promised interpretation, the stated reversal bounds.
- For Lemma 4, `WPDA.Direct.indexed_algebra` uses matrix representatives for fractions. The division-ring statement `WPDA.Direct.indexed_division` assumes `Direct.MatrixModel`. The formalization does not construct an abstract skew field of fractions.
- For Lemma 7, the Lean proof uses a periodicity argument with word blocks. The paper uses the theorem of Small and Warfield.

The unnumbered word-column lemma has a separate sufficient test in `WPDA.Test.word_columns`. Unnumbered remarks, computational examples and `verify.py` remain outside Lean.


Unpack the archive into a `lean4/` subdirectory beside `main.tex` and `verify.py` to run the offline integrity check:

```sh
mkdir -p lean4
tar -xzf weighted-pushdown-automata-bounded-height-reversals-lean4-v112.tar.gz -C lean4
(cd lean4 && shasum -a 256 -c SHA256SUMS && python3 -I -B -W error audit.py && python3 -I -B -O -W error audit.py)
```

## Release history

The dates distinguish GitHub releases from Zenodo record creation. Both use UTC. The publication date on Zenodo is 2026-12-31 for each version.

| Version | GitHub release | Zenodo record created | Result |
| --- | --- | --- | --- |
| [v1.0.0](https://doi.org/10.5281/zenodo.25847956) | [2026-12-31](https://github.com/zxcipo753/weighted-pushdown-automata-three-four-reversals-equivalence/releases/tag/v1.0.0) | 2026-12-31 | *Decidability of Equivalence for Three- and Four-Reversal Weighted Pushdown Automata over Effective Fields* covered up to four reversals (v1 DOI 10.5281/zenodo.25847956). |
| [v1.1.0](https://doi.org/10.5281/zenodo.25854318) | [2026-12-31](https://github.com/zxcipo753/weighted-pushdown-automata-three-four-reversals-equivalence/releases/tag/v1.1.0) | 2027-01-01 | One algorithm handles every supplied finite bound over any effective commutative field. |
| [v1.1.1](https://doi.org/10.5281/zenodo.25890966) | [2027-01-01](https://github.com/zxcipo753/weighted-pushdown-automata-three-four-reversals-equivalence/releases/tag/v1.1.1) | 2027-01-02 | The accompanying Lean 4 archive covers the numbered results without changing their statements. |
| v1.1.2 | [2027-01-02](https://github.com/zxcipo753/weighted-pushdown-automata-three-four-reversals-equivalence/releases/tag/v1.1.2) | 2027-01-02 | Exposition refined across the proof sections and Lean 4 archive updated (`-v112.tar.gz`) without changing any numbered statement. |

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

Checksums are verified before rebuilding because recompilation can change the PDF timestamp and digest. The commands below assume the release directory as the working directory.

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
- The inverse-path test compares the 1,023 binary words through length nine with the coefficients of $(1-X)^{-1}$. Each mutation suppresses one split only between two advancing inverse pieces. Both exterior rules remain active.

| Omitted internal split | Changed integer coefficients | Witnesses (original → mutated) |
| --- | ---: | --- |
| $(2,0)$ | 0 | No such internal split occurs |
| $(1,1)$ | 134 | `bb` 4 → 0 and `abbbab` 1 → 0, the latter also in characteristic two |
| $(0,2)$ | 44 | `abb` 1 → 2 |

- For a layered machine with two saved colors, direct paths and a first-return recursion agree on 91 tables. Traversing histories with stays and counting placements of stays both give 2,144,299 admissible history and bound pairs through length twelve.
- Symbolic examples use $\mathbb F_p(s)$ for $p=2,5,101$. At width one the restart constraints have rank six in each field, and each of the 63 continuations through length five agrees with the pure matrix update on a surviving column. This test imposes only the restart constraints. At each of two widths a separate check tests both coordinates for the combined block $a+b$. The zero certificate checks both components under each letter update.

The program checks these examples. It does not implement a general equivalence solver or verify the universal dimension bounds and termination proof.

## AI Disclosure

Qian Peng and Peiwei Wu conceived the research program, formulated the algorithmic framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

## Release files and license

`main.tex` and `main.pdf` contain the preprint. `verify.py` is the standalone test suite. `CITATION.cff` describes the accompanying software and `.zenodo.json` describes the preprint. `SHA256SUMS.txt` lists digests of the six release files (`CITATION.cff`, `LICENSE`, `README.md`, `main.pdf`, `main.tex`, and `verify.py`). The manuscript and `verify.py` are distributed under [CC BY 4.0](LICENSE). The separate Lean 4 archive licenses its original sources and verification scripts under the MIT License.
