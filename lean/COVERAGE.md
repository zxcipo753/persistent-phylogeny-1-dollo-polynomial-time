# Persistent phylogeny proof inventory

**Quadruple-kernel replay PASSED across all 204 registered propositions and 822 export targets.** The formalization contains **102 Lean files** (`PersistentPhylogeny.lean` plus 101 modules under `PersistentPhylogeny/`), **30,966 lines**, **0 forbidden constructs**, **204 registered propositions** (each with native `rfl` Spec-Gates in both `SpecGate.lean` and `Audit.lean` and conjoined in parameter-free `Audit.verified_bundle`), **64 definition-pinned algorithm and encoding modules**, and **822 export targets**. All 10 pinned core modules and toolchain/manifest files are preserved byte-for-byte.

## Verification summary (4/4 Quadruple-Kernel PASS)

- **Toolchain**: `leanprover/lean4:v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Kernel 1 (`lake --wfail build PersistentPhylogeny PersistentPhylogeny.Audit` + `#print axioms`)**: PASS (`1119/1119` jobs, `0` errors, `0` warnings; `822/822` targets checked — `800` depend solely on subsets of `[propext, Classical.choice, Quot.sound]`, `22` depend on no axioms).
- **Export (`leanexport PersistentPhylogeny.Audit -- <822 targets>`)**: `99,143,073` bytes (`1,921,592` NDJSON lines, `12,235` exported top-level declarations, axioms strictly `Classical.choice`, `Quot.sound`, `propext`).
  - Uncompressed NDJSON SHA-256: `9b1727c31d7c2a22d5cdbab74e396fa4babdd79a6d4720b02100f6abc0ab255a`
  - Gzipped archive (`audit_4k_pass/persistent_phylogeny_25pp_export.ndjson.gz`) SHA-256: `f327aeb8cdfe929d8e76be316cbc0fb5a20a2fb54b27a3c0a1b5ab4ee62bf544`
- **Kernel 2 (`leanchecker --from-export`)**: PASS (`Lean default kernel accepts the solution`).
- **Kernel 3 (`leanchecker-paranoid --from-export`)**: PASS (`Lean default kernel accepts the solution`).
- **Kernel 4 (stock Rust `nanoda_bin`)**: PASS (`Checked 13112 declarations with no errors`).

## Verification boundary

The entry point `PersistentPhylogeny.lean` imports `PersistentPhylogeny.Audit`. Its parameter-free `verified_bundle` conjoins all 204 registered propositions. Each registered proposition has an equality proved by `rfl` in `SpecGate` and in `Audit`, and each implementation theorem is an export target. The statements quantify mathematical conditions such as downward closure, a graph degree bound, or correctness of the decision tree being lower-bounded.

`python3 check_lean.py --static-only --require-complete` checks the complete registered source inventory: toolchain and manifest pins, eight preserved core modules, forbidden constructs, delimiters, scopes, imports, reachability, normalized statements, implementation signatures, both `rfl` gates, public theorem registration, exact conjunction, axiom requests, and normalized definitions across 64 algorithm and encoding modules. Full replay mode (`python3 check_lean.py --require-complete --threads 8 ...`) additionally runs warning-strict compilation, `#print axioms` verification, NDJSON export inspection, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin`.

## Theorem 1 and the extension theorem

| Paper result | Lean source and scope |
| --- | --- |
| Lemma 2 and tree output | `Reconstruction.lean` connects indexed losses to trees, including distinct rules on duplicate supports. Loss events are evaluated on descendant rows. |
| Lemma 3 and Theorem 4 | `Hereditary.forcing`, `projected_pair`, `extension_containment`, `extension` and `pairwise` handle indexed closure. Unforced pairs project to child unions inside the old pair and retain the observed difference. `nonhereditary` gives the four-row obstruction. |
| Candidate choice | `DirectOffers.lean` computes the least quiet region containing a live column by growing across crossings. A second growth loop gives a quiet deletion, a complement test, or three proposed clades. `direct_offers` checks those alternatives. |
| Closure | `QueueScan.lean`, `QueueStep.lean`, `QueueLoop.lean` and `QueuePlan.lean` implement a list of pending clades, a bank of live bits and deferred loss queries. Each crossing retires one column and pushes its two events. `queue_trial` gives the indexed trial contract, including residual feasibility and legal queries. `queue_resources` bounds structural work per trial by `920 * n * m * min(n, m)` and checkpoint capacity by `16 * n * m` words. |
| Direct decision & reconstruction | `Direct.lean` and `Uniform.lean` (`Uniform.direct_reconstruction`) give at most `3m` legal queries, exact recognition on feasible inputs, and a valid, rule-respecting tree with at most `2m` edges. |
| Amortized whole-run Theorem 1 | `RowClasses.lean`, `RunState.lean`, `RunQueue.lean`, `Containers.lean`, `Growth.lean`, `Refine.lean`, `RunMemory.lean`, `DenseCosts.lean`, `ClockRace.lean`, `Online.lean`, `RunPass.lean`, `RunLoop.lean`, `EmitRun.lean`, and `WholeRun.lean`. `Run.online_race` verifies an online one-slot-at-a-time race scheduler equivalent to the accounting clock. `Run.emission` emits the compact tree without quadratic bit minimization. `Run.whole_dense` proves end-to-end correctness (`Complete M L r`), `≤ 400*m` legal queries, `≤ 6,600,000 * n * m * min(n, m)` deterministic block-accounted work, `≤ 4,096 * n * m` workspace words, and valid rule-respecting `CompactTree` output with `≤ 2m` edges iff `TreeExists`. |
| Three-row lower bound | `Hereditary.three_row_lower` uses one anchor and `m` further columns: every correct deterministic adaptive Boolean decision tree asks at least `m` questions on the affirmative input. |

## Ordinary retries and the layered examples (Sections 7–9)

- `Components.lean` and `MainTheorem.lean` cover Lemma 5 and Corollary 6. `Ordinary.safety` and `Retries.lean` cover arbitrary orders, universal deletions, component growth, completed traces, and `executable_retries`.
- `Search.lean`, `PackedSearch.lean`, `NegativeLayers.lean`, and `FlatRetries.lean` cover the finite branching examples (`4x3`, `6x4`, hidden columns, split components, empty active list, `5x5`/`6x6` shortcuts), the stack call recurrences, `cycle_impossible`, `decode_layers`, `flat_visit`, and the exact separating counts (`flat_policy_counts`: `K_0` failed trial takes 5 ordinary-list calls vs 1 active-list call).
- **All-depth full-mask branching (`Expanded.lean`, `FullBlocks.lean`, `FullGains.lean`, `FullLists.lean`, `FullCounts.lean`, `FullInput.lean`)**:
  - `Expanded.expanded_active`: proves `Fails true (F 0) 1`, `Fails true (F (k+1)) (2 * activeCalls k + 2)`, exact closed form `Fails true (F k) (3 * 2^k - 2)` for all `k : ℕ`, and `¬ HasZeroRootPersistentTree (4 + 4*k) (4 + 3*k) (Search.cycleData k)`.
  - `Expanded.expanded_ordinary`: proves `HasZeroRootPersistentTree (5 + 4*k) (5 + 3*k) (Search.data k)`, `FailedTrial false (K k) (star (width k)) (ordinaryCalls k)` with `2^k ≤ ordinaryCalls k` for all `k : ℕ`, `ordinaryCalls 0 = 5`, and `Search.initialTrial false 3 (Search.readAll (Search.data 0)) [24] = (false, 5)`.
  - `Expanded.full_inputs`: connects the uncompressed full-mask families `F k` and `K k` bit-for-bit to the input matrices (`Reads (F k) (Search.cycleData k)` and `Reads (K k) (Search.data k)`).

## Shared budgets and Appendix A (Theorem 8)

| Paper result | Lean source and scope |
| --- | --- |
| Boolean obstructions | `Projections.lean`, `Joint.lean` and `Counterexamples.lean` give the three Boolean images, majority obstructions, four-arm local failure and the `3^k` joint-oracle adversary (`Joint.adversary`). |
| Small budgets (`b ≤ 1`) | `UnitBudget.lean`, `Elimination.lean`, `Buffered.lean`, `SmallBudget.lean`, `Sweeps.lean`, `BudgetWork.lean`, `WordMasks.lean`, `WordClosure.lean`, `WordGreedy.lean`, `WordBudget.lean`, `WordSAT.lean`, and `EncodedTime.lean`. `EncodedTime.deterministic_small` proves exact decision on the input bit banks in at most `4096 * (n + m + 1)^6` charged operations for `b ≤ 1`. |
| Certificates (`InNP`) | `BitVerifier.lean` defines a fixed instruction language of bit reads, Boolean gates, counters, comparisons and nested column loops. `in_np` proves membership in `InNP` with one proposed loss bit per input cell and at most `256 * (n + 1) * (m + 1)^2` steps. |
| Unconditional Karp reduction (`b ≥ 2`) | `Matching.lean`, `Encoding.lean`, `BitReduction.lean`, `AddressLists.lean`, and `Karp.lean`. `Karp.graph_karp` proves `InNP (problem (t + 2))` and an explicit quadratic many-one reduction from `Graph3Colorable` on `DegreeFour` graphs to every fixed budget `b = t + 2 ≥ 2` on `MatchingFormat` instances (perfect matching, column multiplicity `≤ 4`, support size `2` when `b = 2`), with both buffer volume and construction work bounded by `(8192 + 4096 * (b - 1)) * (v + e + 1)^2` and both directions of equivalence proved unconditionally (classical NP-hardness of `DegreeFour` 3-colorability is cited externally). |

## Theorem 9 and the interval appendix (Appendix D)

| Component | Lean source and scope |
| --- | --- |
| Supplied or recovered order | `Intervals.two_runs`, `RankScan.lean` (`≤ 7nm` order check), `Order.lean` (`Intervals.one_call`), and `OrderRun.lean`. |
| Dynamic hierarchy, crossing scan, projection, sparse discovery & halving | `Hierarchy.lean`, `HierarchyInsert.lean`, `HierarchySchedule.lean`, `RankTable.lean`, `IntervalCrossing.lean`, `ForestOwners.lean`, `ChildRanks.lean`, `SparseGraph.lean`, `Adjacency.lean`, `Discovery.lean`, `DiscoveryPrefix.lean`, `EndpointBank.lean`, `EndpointSweep.lean`, `EndpointPrefix.lean`, `ChildSearch.lean`, and `ForestSearch.lean`. |
| Live record directory & interval cuts | `RunLabels.lean`, `LiveRecords.lean` (`record_flags`, `complement_lookup`), `RecordBank.lean` (`live_directory`), `RunOrder.lean`, `RunPrefix.lean` (`interval_cut`), and `FastPrep.lean` (`sparse_preparation`). |
| Whole-run `O(nm)` interval execution | `WholeRun.whole_interval` (`≤ 6,600,000 * n * m` work, `≤ 400*m` queries, `≤ 4,096 * n * m` space), `OrderRun.checked_order` (`≤ 6,600,007 * n * m` including order check), and `OrderRun.one_call_run` (on unrestricted success, proves that a valid two-interval permutation `ρ` exists for every downward-closed rule `L` and executes `checked ρ` in `≤ 6,600,007 * n * m` work; linear-time extraction of `ρ` from the returned tree is justified analytically in the manuscript). |
| Cell probe lower bound | `Probes.cell_lower` forces every correct deterministic adaptive tree to probe at least `(n - 4)(m - 3)` cells on an affirmative input for `n ≥ 5` and `m ≥ 4`. |

## Model-refinement boundary notes (`OPEN_WORK`)

All 204 registered specifications of `main.tex` are formalized and verified across the kernel checks above. For complete transparency on the formalization abstraction boundary, `check_lean.py` retains `paper_complete: false` with four model-refinement / scope notes:

1. Validate the block costs and workspace reservations in `WholeRun`/`RunPass` directly against a word-array bit representation (currently `WholeRun` uses synchronous deterministic block-cost accounting over `Finset (Fin n)` states).
2. Identify the checked expanded-mask big-step call semantics (`Expanded.Fails`, whose base case calls `Search.flat` directly and whose inductive step uses `Search.candidates` on monotone quotient charts) with the executable `Nat`-bitmask evaluator `Search.flat` at arbitrary depth `k`.
3. Refine remaining live-record primitives in `LiveRecords.lean` (`childSize` inside `complement_lookup`) from `Finset` maximum queries to a mutable interval-array representation.
4. For the second sentence of Theorem 9 (`OrderRun.one_call_run`), Lean proves sound rejection and existence of a valid two-interval permutation `ρ` upon unrestricted success; linear-time extraction of `ρ` by traversing the returned tree is proved analytically in the manuscript.

## Independent finite checks

- `python3 -B checks/test_audit.py`: static regression suite (4 tests exercising 46 source mutations, an unreachable module, and toolchain/manifest pins) — **PASS**.
- `python3 -B checks/verify_models.py`: cross-checks 7,200 hereditary inputs, 91,520 small-budget decisions, 237 degree-four instances / 18,453 colorings, 33,537 hierarchy sequences / 64,323 child assignments, 5,001 sparse-graph/prefix inputs, 137,702 crossing/projection pairs, 9,779 order cases, and full retries through depth 4 (expanded active masks through depth 8) — **PASS**.
- `python3 -B checks/verify_structures.py` and `python3 -B checks/verify_whole.py`: cross-checks 24,288 whole-run schedules/emissions and expanded active/ordinary call counts through depth 6 (`active = 190`, `ordinary failed trial = 5465`) — **PASS**.
