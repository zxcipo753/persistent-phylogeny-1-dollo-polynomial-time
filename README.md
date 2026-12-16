# 1-Dollo Persistent Phylogeny with Hereditary Loss Constraints

[![Lean 4 Quadruple-Kernel Verified](https://img.shields.io/badge/Lean%204-4%2F4%20Kernels%20%2B%20nanoda__bin%20PASS-brightgreen)](lean/PASS_4K_READY.md)

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au) · December 17, 2026 · v3.0.0  
[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Lean 4 formalization](lean/) · [Repository](https://github.com/zxcipo753/persistent-phylogeny-1-dollo-polynomial-time)

## Manuscript

The source contains the bibliography, algorithms and tables. A single command in this directory builds the paper.

```sh
tectonic main.tex
```

The supplied PDF was built with Tectonic 0.17.0. The finite checks and Lean library can be used independently of the typesetting system. To check the distributed files, run `shasum -a 256 -c SHA256SUMS.txt` before rebuilding.

## Python checks

Use Python 3.9 or later and the standard library. Keep the four programs together. The first and last commands below select different suites of the same unrestricted solver.

```sh
python3 -B verify_1dollo_polytime.py --fast
python3 -B verify_hereditary.py
python3 -B verify_budgets.py
python3 -B verify_intervals.py
python3 -B verify_1dollo_polytime.py
```

The first four commands passed with Python 3.12.16. The last command selects the larger historical suite. A successful program prints PASS. All general results have mathematical proofs. The Python implementations use integer masks, lists and sets for clarity. The RAM accounting in the paper concerns the indicated data structures and does not follow from timings of these programs.

### Recognition and reconstruction

For row number j use bit j−1. List initially inactive columns by their supports and initially active columns by their zero sets. Indices passed to the membership test are zero based. The function below returns a loss vector or None, together with a count of queries including retries. Supply a fixed membership test for each column with a nonempty downward-closed allowed family. Empty losses are implicitly admissible. The compact tree contains a parent and signed one-based event for each edge plus the vertex of each row. The active columns follow the inactive ones in the event numbering.

```python
from verify_hereditary import recognize, read_losses
from verify_1dollo_polytime import make_tree, valid_tree

n, supports, fixed = 3, (6, 3), ()
losses, queries = recognize(n, supports, fixed, lambda i, b: i == 1 or b == 0)
if losses is None:
    raise RuntimeError("Expected a solution")
tree = make_tree(n, supports, losses, fixed)
if not valid_tree(n, supports, tree, fixed) or read_losses(n, tree, 2) != losses:
    raise RuntimeError("Invalid reconstruction")
print(losses, queries)
```

- **Hereditary families.** The independent test in `verify_hereditary.py` inserts labeled leaves into binary trees, indexes all nested clade differences and intersects topology masks. It checks the extension equivalence and the reference recognizer of Section 6. It also checks returned loss domains, laminarity, signed events and row placements. A reverse traversal compares observed loss descendants with the recorded sets. Expected results are 25,256 feasible and 83,424 infeasible cases on four rows. The 1,500 samples on five through seven rows use seed 41563 and give 346 feasible cases. The test includes the three-row query lower bound and the denial of each copy in turn.
- **Shared budgets.** For budget one, `verify_budgets.py` tests all 715 multisets of four pair or triple supports on four rows and all 64 simple graphs on the columns. It compares the direct inequality test with the Boolean formula, using completion enumeration for its single and pair tests. For larger budgets it checks the three-arm block with one to four copies, two disjoint blocks, and the auxiliary blocks for budgets two through eight. These are local checks of the reduction in Theorem 8.
- **Interval prefixes.** The program `verify_intervals.py` compares the weighted halving procedure with explicit unions in 667,655 exhaustive cases and 5,000 samples with seed 31579. It implements the selection subroutine only. Theorem 9 requires an order with at most two runs per initially inactive support or a separate ordinary reconstruction call. The linear implementation of that call is external to this package.

### Unrestricted recognition

The function `greedy` in `verify_1dollo_polytime.py` implements Section 5. The program also enumerates changes on common binary tree topologies, tracks global event budgets across both subtrees, enumerates paired completions, and tests two red-black reduction conventions. Its independent replay checks legal parent references, flips, use of each event and row states. The topology index on eight rows includes 135,135 trees. The search experiment counts calls to `visit`, including repeated calls on equal components. Decisions made inside a safety test do not enter that count.

The following are the recorded full-suite results on Python 3.9.7. Suites overlap. Random counts refer to the indicated seeds. The short suite uses different sizes, including 1,000 nonmaximal samples and layers through four.

| Input family | Feasible | Infeasible |
|---|---:|---:|
| All labeled matrices, one to three rows, one to four columns | 5,050 | 0 |
| All labeled matrices, four rows, one to four columns | 69,832 | 72 |
| Four rows, arbitrary width after simplification | 864 | 160 |
| Five rows, at most four distinct nonconstant supports | 31,566 | 365 |
| Six rows, at most three distinct nonconstant supports | 39,654 | 120 |
| Connected nonmaximal samples | 4,186 | 814 |
| Seven rows and eight columns, sampled | 5 | 59 |
| Eight rows and eight columns, sampled | 1 | 63 |
| Eight rows and eight columns, generated from hierarchies | 64 | 0 |
| Four rows, three supports and two prescriptions | 18,144 | 14,980 |
| All reduced four-row families and up to two nontrivial proper prescriptions | 8,864 | 48,480 |

The nonmaximal sample uses seed 161101017. The larger sampled and generated cases use seed 250718281. Under the conventions of Section 8 the four rules in Appendix B missed respectively 0, 1,405, 642 and 1,082 feasible inputs. No false positives were recorded. The filtered active list yielded 8,177 first-step residual component occurrences on feasible cases, including 1,983 with more than one choice. These numbers depend on the filter and tie rules. They do not test all incidence-minimal safe species.

## Formal verification in Lean 4

The [`lean/`](lean/) directory pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (`102` files, `30,966` lines, `204` registered specifications, `822` exported targets, `0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`).

```sh
cd lean
lake --wfail build PersistentPhylogeny PersistentPhylogeny.Audit
python3 check_lean.py --static-only --require-complete
```

All `822/822` exported targets depend solely on `[propext, Classical.choice, Quot.sound]` and pass four kernel checks on the identical proof export (`12,235` top-level declarations, raw NDJSON SHA-256 `9b1727c31d7c2a22d5cdbab74e396fa4babdd79a6d4720b02100f6abc0ab255a`): `lake --wfail build` (`0` warnings), `leanchecker --from-export`, `leanchecker-paranoid --from-export`, and stock Rust `nanoda_bin` (`13,112` declarations, `0` errors). The compressed proof export archive (`persistent_phylogeny_25pp_export.ndjson.gz`, 15 MiB) is attached to the GitHub `v3.0.0` release.

Appendix C and [`lean/COVERAGE.md`](lean/COVERAGE.md) specify the exact formalization scope: Lean verifies the paired-event characterization, hereditary forcing and extension with containment, component reductions, ordinary retries, recognition and compact reconstruction with linear query bounds, deterministic query and cell-probe lower bounds, the small-budget algorithm, the polynomial certificate verifier, and the quadratic reduction from degree-four graph three-colourability. For dense inputs and supplied two-interval orders, Lean bounds block charges and reserved storage for a round-robin schedule; after successful unrestricted reconstruction Lean proves that a suitable two-interval order exists, while extracting it from the returned tree in linear time, word-RAM bit-array details, and arbitrary-depth equivalence with the flat bit-mask evaluator remain analytic.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
