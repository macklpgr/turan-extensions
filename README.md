# Extending the cyclic construction in Turán's tetrahedron problem

[Read the manuscript](main.pdf) · [TeX source](main.tex) · [Citation](CITATION.cff)  
Mack Grenfell, contributor · 22 December 2026 · Manuscript and checks, version 1.0

Fix three old classes of size *m* ≥ 1. Keep every transversal triple and every triple with two vertices in one class and one in the next. Among tetrahedron-free extensions, the maximum number of **additional** edges is given below, with M = (5m² − m)/2.

| New vertices | Maximum increment | Where to look |
|---|---:|---|
| 1 | M | Theorem 2 classifies every maximum link, including the split K₃,₃ at m = 2. |
| 2 | 2M + 2m | Theorem 3 fixes the codegree. Proposition 5 and Lemma 6 describe equality. |
| 3 | 3M + 6m + 1 | Section 5 proves the bound. Theorem 7 lists all maximisers containing the new triple. |

At codegree 2m + k, for 0 ≤ k ≤ m, the minimum total loss from the two individual link maxima is k(k+1)/2. For three new vertices without their triple, Section 5.2 gives a recursive equality criterion. It realises one of eight necessary numerical patterns for every m. Realisability of the other seven is unresolved here.

Theorem 8 allows deletions on the original vertex set. Deleting b cyclic edges permits a net gain of at most 800 b^(4/3)/m. This permits a positive gain. The unrestricted tetrahedron density problem remains outside the results.

## Reproduce the checks

Use a clean copy of the directory and installed tools. The Python tests need Python 3.10 or later and only its standard library. The Lean file uses the standard library in Lean 4.35.0, pinned by [lean-toolchain](lean-toolchain). No Mathlib, Lake project, other theorem files or generated inputs are needed. With the pinned compiler already installed, the checks run offline.

For a quick integrity check and the finite tests, run

```sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/test.py
```

For the manifest, all Lean checks, the finite tests and a temporary clean build of the paper, run

```sh
python3 -B checks/replay.py --pdf
```

Omit `--pdf` to skip typesetting. The script uses `lean` on PATH or the compiler specified in the `LEAN` environment variable. It requests one Lean worker. To run just the formal part use `lean -j1 checks/Arithmetic.lean`. The PDF was built with pdfLaTeX from TeX Live 2026, using the packages listed in the preamble, including mathpazo and microtype. The bibliography is in the source. Run pdfLaTeX three times on `main.tex` for a manual build. The replay compares the rebuilt PDF with the supplied one and reports any byte difference. Fonts and TeX versions can affect that comparison. The checksum file covers every distributed file except itself.

## What was checked

[Arithmetic.lean](checks/Arithmetic.lean) checks implications over integers. The proofs use the Lean kernel, with no external certificates, native decision procedures or admitted results. The printed axiom lists contain only standard Lean axioms.

| Lean declarations in namespace Cyclic | Scope |
|---|---|
| family, first, secondIdentity, second, thirdIdentity, third | Formula (6), the three lower bounds for twice the deficit, nonnegativity and necessary equality conditions given the weight constraints |
| deletion, pairMaximum, witness, increment | Doubled link-sum recurrence, the quadratic loss, witness count and balanced three-vertex increment |
| pairSlack, rounding | Nonnegative pair slack, its zeros, integer rounding for three deficits and the two zero-slack pairs at equality |

The graph reduction, deletion argument, classification, perturbation theorem and appendices are written proofs. Lean does not certify those graph arguments.

[test.py](checks/test.py) constructs the old triples and tests ordinary graph masks. It checks saturation and witnesses, branches on the first deleted pair of a forbidden triangle, and cross-checks against all masks at m ≤ 2. At these orders it optimises the entire pair profile by a subset maximum transform. With the new triple absent it computes independence numbers and joins pairs by their scores, retaining all ties. It also checks the cover table, all eight numerical patterns, a counterexample to a stronger deletion rule, and all 2,744 nested orientations at m = 2, including the variance identity and reversal bounds.

| Counts with old labels fixed | m = 1 | m = 2 | m = 3 |
|---|---:|---:|---:|
| Maximum links | 3 | 25 | 93 |
| Tight pairs at excess one | 3 | 42 | 378 |
| Three-vertex maxima with new triple | 2 | 10 | 56 |
| Three-vertex maxima without new triple | 3 | 6 | 9 |

New labels are ignored. At m = 3 the triple counts are reduced searches. With the triple present the search uses maximum links and disjoint covers. Without it the search uses two tight pairs of excess one or two, as proved in Section 5.2. The finite tests are cross-checks. No general theorem relies on a search result.

## Attribution and limits

Mack Grenfell supplied the research direction and working material. Earlier Claude Opus 5.6 reports supplied much of the mathematics, including the link analysis, deletion and rounding arguments. The supplied working notes sharpened the link and perturbation estimates. OpenAI Codex wrote the paper and checks, reviewed the arguments, and developed the recursive equality rule, cover analysis and present-triple classification. Appendix C records these roles.

No human verification, peer review or priority is claimed. The comparisons with previous work use the available research context. The references are selective and do not constitute an exhaustive overlap check. The argument is self-contained. The manuscript date does not imply public release.
