# A Polynomial-Time Algorithm for General 1-Dollo Persistent Phylogeny via Laminar Closure

**Qian Peng** (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and **Peiwei Wu**  
December 12, 2026

Given a binary matrix, can its rows occur in a rooted tree where each character is gained at most once and lost at most once across the whole tree? The usual root is all zero. A specified subset of characters may also start active and can then only be lost. A row may label the root or an internal vertex, and several rows may share a vertex.

## Results

- **Theorem 1** gives a deterministic algorithm for arbitrary $n\times m$ matrices. For $n,m\geq 1$ it uses $O(n^3m^3)$ worst-case time and $O(nm+n^2)$ space including the compact output. It constructs a tree with at most $2m$ single-event edges on success, without backtracking.
- **Theorem 4 on laminar closure** characterizes when a realizable family is compatible with additional prescribed clades. If a support $S$ crosses a required clade $D$, the gain must be $D\cup S$ and the loss must be $D\setminus S$. Iterating this rule either produces a crossing or certifies extendibility. The algorithm tests all pending supports before committing to a component-wide gain. A bare prescription constrains the hierarchy and need not carry an event in the output tree.
- **Sections 6–8** examine Proposition 74, Algorithm 2 and Theorem 75 using the [HTML numbering of arXiv:1611.01017v2](https://arxiv.org/html/1611.01017v2). A four-row instance has two safe next sources. On six rows both choices leave connected, nonempty reducible components without universals. A separate star example has a safe species in the active skeleton even though filtering by ordinary sources leaves the active list empty.
- **The degenerate-skeleton shortcut** fails in both batch orders on five rows and in all six orders of three maximal characters on six rows. These examples count distinct projected profiles. Lemma 7 proves completeness of the ordinary list with full retries and no shortcut. Layered examples force exponentially many recursive visits on realizable inputs under an allowed trial order. The [published maximal-graph result](https://doi.org/10.1007/s11047-025-10039-4) concerns incomparable supports.
- **Section 9** gives three projections of completions that fail majority closure, ruling out direct 2-CNF representations of those relations even with existential auxiliary variables.

## Reproduce the finite checks

Use Python 3.9 or later. The verifier uses only the standard library. Run the shorter deterministic suite from the repository root.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_1dollo_polytime.py --fast
```

Run the full suite to reproduce the coverage tables in Section 10.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_1dollo_polytime.py
```

Both modes print `PASS` on success and raise an exception on a failed check. Both check the two six-row examples, replay the exact five-column event order and both branches in Section 7, and verify each of the seven loss tuples in the Section 9 table.

The full suite compares the recognizer with tree enumeration, paired-column completion and two red-black reduction conventions. It replays the constructed trees, checks 33,124 and 57,344 prescribed-clade cases in two overlapping experiments, and compares source-list rules on 5,000 connected non-maximal samples with seed `161101017`. The reported samples used Python 3.9.7. The filtered active search runs through $k=8$ on both layered families and the ordinary search through $k=4$ on the realizable family. On the latter family the program checks a lower bound on total recursive calls. Section 8 proves the bound on visits to the failed base.

## Read a certificate

Column masks store row 1 in the least significant bit. For example, the three masks below encode the supports $\{1,2\}$, $\{1,3\}$ and $\{1,4\}$.

```python
from verify_1dollo_polytime import greedy, make_tree, valid_loss, valid_tree

columns = (0b0011, 0b0101, 0b1001)
losses = greedy(4, columns)
if losses is None:
    raise ValueError("No realization")
tree = make_tree(4, columns, losses)
print(valid_loss(4, columns, losses), valid_tree(4, columns, tree))
```

Each gain mask is the bitwise union of its support and loss masks. The compact tree uses a root state vector, one parent and signed event per non-root vertex, and one vertex index per row. The Python interface infers the root state from the column order. Vertex 0 is the root. Edge $j$ creates vertex $j$, and a positive or negative one-based character index denotes a gain or loss.

Pass the zero masks of initially active characters as `fixed=` to all four functions, leaving only initially inactive supports in `columns`. The active bits follow the inactive ones and start at one. Each nonempty active zero set supplies a loss edge. All masks must lie between zero and $2^n-1$, inclusive.

## Repository layout

| File | Contents |
| --- | --- |
| [main.tex](main.tex) | Manuscript, proofs, counterexamples, coverage tables and bibliography |
| [verify_1dollo_polytime.py](verify_1dollo_polytime.py) | Constructive recognizer, independent decision procedures and finite checks |
| [README.md](README.md) | Overview and reproduction instructions |
| [CITATION.cff](CITATION.cff) | Machine-readable citation and preferred manuscript citation |
| [.zenodo.json](.zenodo.json) | Preprint deposit metadata |

## Citation

Qian Peng and Peiwei Wu. [*A Polynomial-Time Algorithm for General 1-Dollo Persistent Phylogeny via Laminar Closure*](https://github.com/zxcipo753/persistent-phylogeny-1-dollo-polynomial-time). Preprint, December 12, 2026.
