# Decidability of Equivalence for Three- and Four-Reversal Weighted Pushdown Automata over Effective Fields

Qian Peng and Peiwei Wu · 2026-12-31

[Correspondence with Qian Peng](mailto:qianpeng@student.unimelb.edu.au) · [Repository](https://github.com/zxcipo753/weighted-pushdown-automata-three-four-reversals-equivalence)

## Result

Theorem A decides whether a linear series plus a finite sum of products of two linear series vanishes. Each product sums over all input cuts, including both end cuts. Theorem B applies the test to equivalence of one-way weighted pushdown automata with at most three or at most four stack-height reversals. The paper also gives the reductions for zero, one and two reversals.

The weights lie in an effective commutative field of arbitrary characteristic. Silent moves are allowed. Each word must have finitely many successful paths or derivations before cancellation. A reversal is a sign change after height-preserving steps have been removed. Acceptance may leave a nonempty stack.

The proof establishes termination without an explicit complexity upper bound for the unmarked-cut test or for three and four reversals. The witness bound in Section 10.2 applies only to one peak. General finite bounds of five or more reversals allow three or more peaks, products of three or more linear series and nested nonlinear children. Equivalence remains open for these bounds and for general field-weighted or unambiguous context-free grammars.

## Reading the proof

- Sections 1–2 introduce the cancellation example, the two decision problems and linear elimination.
- Sections 3–6 prove the linear growth bound using finite-state suffix weights.
- Sections 7–9 construct and verify word families with one repeated block and give the terminating decision procedure.
- Section 10 proves both reductions between automata and the unmarked-cut problem. Sections 11–12 describe the examples, the scope of computation and open problems.

## Files

| File | Contents |
| --- | --- |
| `main.pdf` | Typeset preprint |
| `main.tex` | Self-contained source, including proofs and bibliography |
| `verify.py` | Finite algebraic sanity checks using the Python standard library |
| `CITATION.cff` | Citation information |
| `.zenodo.json` | Preprint metadata |
| `LICENSE` | Creative Commons Attribution 4.0 International license |
| `SHA256SUMS.txt` | SHA-256 digests for the seven other files |

## Reproduction

Run the following commands from this directory. Check the original file digests before rebuilding, since a new PDF may have a different timestamp.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -B -W error verify.py
tectonic main.tex
```

Python 3.8 or later suffices. Keep assertions enabled. For a strictly offline build with the TeX resources already cached, use `tectonic -C main.tex`. No separate bibliography processor or external manuscript files are needed.

The program checks the two example widths by integer cut sums on every binary word through length ten. Over the rational function fields with prime moduli 2, 5 and 101, it checks particular derivative families symbolically, including examples that must fail after a term is changed. Other checks cover quotient identities, noncommuting matrix weights, a polynomial-block probe and cyclic matrix evaluations. A successful run prints two comparison summaries followed by one line for each modulus.

These finite checks do not constitute a general proof certificate. The program does not convert pushdown machines or enumerate arbitrary certificates. The termination argument is in the paper.
