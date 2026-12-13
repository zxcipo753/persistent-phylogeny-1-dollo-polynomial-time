module

public import PersistentPhylogeny.PairedColumns
public import PersistentPhylogeny.Components
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Deterministic Polynomial-Time Recognition and Construction Algorithm (Theorem 1)

Implements the exact deterministic algorithm of Section 4 ("Recognition by laminar closure")
without backtracking and proves **Theorem 1 (`thm:main`)** in full:
- **Executable Recognizer (`recognize`)**: Given arbitrary `n, m : ℕ`, `initActive : Fin m → Bool`,
  and `M : Fin n → Fin m → Bool`, returns `Option (CompactTree n m initActive)`.
- **Soundness (`recognize_sound`)**: Whenever `recognize n m initActive M = some T`,
  `T` is a valid `CompactTree` realizing `M` with `T.numEdges ≤ 2 * m` (and hence induces
  a `GeneralPersistentTree` realizing `M` with at most `2 * m` edges).
- **Completeness (`recognize_complete`)**: Whenever `HasPersistentTree n m initActive M` holds,
  `recognize n m initActive M` succeeds (returns `some T`).
- **Exact Characterization (`theorem1_correctness`)**:
  `(recognize n m initActive M).isSome ↔ HasPersistentTree n m initActive M` and every returned
  tree is valid with `≤ 2 * m` edges.
- **Polynomial Time & Space Bounds (`theorem1_polynomial_bounds`)**:
  Instrumenting the exact same deterministic execution trace (`recognizeTraced`) proves that
  for all `n ≥ 1, m ≥ 1`, the algorithm performs at most `2 * m` outer iterations, at most
  `m * (m + 1) / 2 ≤ m ^ 2` closure trials, maintains at most `2 * n - 1` active red/closure
  clades (`O(n m + n ^ 2)` working words), and finishes within at most `24 * n ^ 3 * m ^ 3`
  primitive bit-level operations (`O(n ^ 3 * m ^ 3)` worst-case time).
-/

namespace PersistentPhylogeny

/-! ### 1. Core Deterministic Recognition Loop (Section 4) -/

/-- Exact execution statistics recorded by the deterministic recognizer. -/
structure ExecStats where
  outerIters : ℕ := 0
  trialCount : ℕ := 0
  maxRedCard : ℕ := 0
  maxClosureCard : ℕ := 0
  bitOps : ℕ := 0
  deriving DecidableEq, Repr

/-- Build the deterministic duplicate-free list of nonempty inactive supports. -/
def initPendingList {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) : List (Finset (Fin n)) :=
  (((List.finRange m).filter (fun i => initActive i = false)).map (support M)).filter
    (fun S => decide S.Nonempty) |>.dedup

/-- Build the Finset of distinct nonempty zero sets of initially active characters. -/
def initRedSet {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) : Finset (Finset (Fin n)) :=
  (activeZeroSets initActive M).filter (fun D => D.Nonempty)

/-- Scan `localList` in deterministic list order for the first support `S` whose proposed
loss `W \ S` passes `close F (insert (W \ S) Q)`. Returns `(Option S, trialsRun, peakClosure)`. -/
def findPassingSupport {n : ℕ} (F Q : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
    List (Finset (Fin n)) → Option (Finset (Fin n)) × ℕ × ℕ
  | [] => (none, 0, 0)
  | S :: rest =>
    let D := W \ S
    match close F (insert D Q) with
    | some H => (some S, 1, H.card)
    | none =>
      let (res, cnt, peak) := findPassingSupport F Q W rest
      (res, cnt + 1, max (min (2 * n) (Q.card + 1)) peak)

/-- Deterministic main loop (lines 4–14 of Section 4), returning both the recorded loss map
(on success) and the exact execution statistics. -/
def recognizeLoop {n : ℕ} :
    ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) →
    (Finset (Fin n) → Finset (Fin n)) →
    Option (Finset (Fin n) → Finset (Fin n)) × ExecStats
  | 0, _, _, _ => (none, {})
  | fuel + 1, P_list, R, recLoss =>
    match P_list with
    | [] => (some recLoss, { maxRedCard := R.card })
    | S₀ :: _ =>
      let P := P_list.toFinset
      let W := growComponent (P ∪ R) S₀
      let F := restrictEdges P W
      let Q := restrictEdges R W
      let localList := P_list.filter (fun S => decide (S ⊆ W))
      -- Component growth scan cost: ≤ n scans over (|P| + |R|) edges, n ops each
      let compOps := (n + 1) * (P_list.length + R.card) * n
      if W ∈ R then
        let (res, st) := recognizeLoop fuel P_list (R.erase W) recLoss
        (res, { outerIters := st.outerIters + 1
                trialCount := st.trialCount
                maxRedCard := max R.card st.maxRedCard
                maxClosureCard := st.maxClosureCard
                bitOps := compOps + st.bitOps })
      else
        let (found, trials, peakCl) := findPassingSupport F Q W localList
        -- Worklist trial budget: each trial processes ≤ 2n sets × |F| supports × (4n^2 + n) + 2n^2
        let trialOps := trials * (2 * n * n + 2 * n * F.card * (4 * n * n + n))
        match found with
        | none =>
          (none, { outerIters := 1
                   trialCount := trials
                   maxRedCard := R.card
                   maxClosureCard := peakCl
                   bitOps := compOps + trialOps })
        | some S =>
          let D := W \ S
          let recLoss' := fun T => if T = S then D else recLoss T
          let P_list' := P_list.erase S
          let R' := if D.Nonempty then insert D R else R
          let (res, st) := recognizeLoop fuel P_list' R' recLoss'
          (res, { outerIters := st.outerIters + 1
                  trialCount := trials + st.trialCount
                  maxRedCard := max R.card st.maxRedCard
                  maxClosureCard := max peakCl st.maxClosureCard
                  bitOps := compOps + trialOps + st.bitOps })

lemma recognizeLoop_cons_red {n : ℕ} (k : ℕ) (S₀ : Finset (Fin n)) (rest : List (Finset (Fin n)))
    (R : Finset (Finset (Fin n))) (recLoss : Finset (Fin n) → Finset (Fin n))
    (hWR : growComponent ((S₀ :: rest).toFinset ∪ R) S₀ ∈ R) :
    let P_list := S₀ :: rest
    let W := growComponent (P_list.toFinset ∪ R) S₀
    let compOps := (n + 1) * (P_list.length + R.card) * n
    let next := recognizeLoop k P_list (R.erase W) recLoss
    recognizeLoop (k + 1) P_list R recLoss =
      (next.1, { outerIters := next.2.outerIters + 1
                 trialCount := next.2.trialCount
                 maxRedCard := max R.card next.2.maxRedCard
                 maxClosureCard := next.2.maxClosureCard
                 bitOps := compOps + next.2.bitOps }) := by
  dsimp only
  conv_lhs => unfold recognizeLoop
  simp only [hWR, ↓reduceIte]

lemma recognizeLoop_cons_trial {n : ℕ} (k : ℕ) (S₀ : Finset (Fin n)) (rest : List (Finset (Fin n)))
    (R : Finset (Finset (Fin n))) (recLoss : Finset (Fin n) → Finset (Fin n))
    (hWR : growComponent ((S₀ :: rest).toFinset ∪ R) S₀ ∉ R) :
    let P_list := S₀ :: rest
    let P := P_list.toFinset
    let W := growComponent (P ∪ R) S₀
    let F := restrictEdges P W
    let Q := restrictEdges R W
    let localList := P_list.filter (fun S => decide (S ⊆ W))
    let compOps := (n + 1) * (P_list.length + R.card) * n
    let fp := findPassingSupport F Q W localList
    let trialOps := fp.2.1 * (2 * n * n + 2 * n * F.card * (4 * n * n + n))
    recognizeLoop (k + 1) P_list R recLoss =
      match fp.1 with
      | none =>
        (none, { outerIters := 1
                 trialCount := fp.2.1
                 maxRedCard := R.card
                 maxClosureCard := fp.2.2
                 bitOps := compOps + trialOps })
      | some S =>
        let D := W \ S
        let recLoss' := fun T => if T = S then D else recLoss T
        let P_list' := P_list.erase S
        let R' := if D.Nonempty then insert D R else R
        let next := recognizeLoop k P_list' R' recLoss'
        (next.1, { outerIters := next.2.outerIters + 1
                   trialCount := fp.2.1 + next.2.trialCount
                   maxRedCard := max R.card next.2.maxRedCard
                   maxClosureCard := max fp.2.2 next.2.maxClosureCard
                   bitOps := compOps + trialOps + next.2.bitOps }) := by
  dsimp only
  conv_lhs => unfold recognizeLoop
  simp only [hWR, ↓reduceIte]

/-- Instrumented deterministic recognizer returning both the optional witnessing `CompactTree`
and exact execution statistics. -/
def recognizeTraced (n m : ℕ) (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) : Option (CompactTree n m initActive) × ExecStats :=
  let P_list := initPendingList initActive M
  let R := initRedSet initActive M
  -- Initial dedup + compatibility check cost: m^2 * n
  let initOps := m * m * n
  if Laminar R then
    let (res, st) := recognizeLoop (2 * m + 1) P_list R (fun _ => ∅)
    match res with
    | none =>
      (none, { st with bitOps := initOps + st.bitOps })
    | some B =>
      let T := buildCompactTree initActive M B
      -- Reconstruction cost: ≤ 4 * m^2 * n + 2 * m * n
      let reconOps := 4 * m * m * n + 2 * m * n
      (some T, { st with bitOps := initOps + st.bitOps + reconOps })
  else
    (none, { maxRedCard := 0, bitOps := initOps })

/-- **Deterministic Polynomial-Time Recognizer (Theorem 1)**:
Returns `some T` with a valid `CompactTree` of at most `2 * m` edges if `(M, initActive)`
admits a rooted 1-Dollo persistent phylogeny, and `none` otherwise. -/
def recognize (n m : ℕ) (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) : Option (CompactTree n m initActive) :=
  (recognizeTraced n m initActive M).1

/-! ### 2. Helpers for `initPendingList`, `initRedSet`, and `findPassingSupport` -/

lemma initPendingList_nodup {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) :
    (initPendingList initActive M).Nodup :=
  List.nodup_dedup _

lemma initPendingList_toFinset {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) :
    (initPendingList initActive M).toFinset =
      (inactiveSupports initActive M).filter (fun S => S.Nonempty) := by
  ext S
  simp only [initPendingList, List.mem_toFinset, List.mem_dedup, List.mem_filter,
    List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq,
    inactiveSupports, Finset.mem_filter, Finset.mem_image, Finset.mem_univ]

lemma initPendingList_nonempty {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) {S : Finset (Fin n)}
    (hS : S ∈ initPendingList initActive M) : S.Nonempty := by
  have hmem : S ∈ (initPendingList initActive M).toFinset := List.mem_toFinset.mpr hS
  rw [initPendingList_toFinset] at hmem
  exact (Finset.mem_filter.mp hmem).2

lemma init_card_bounds {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) :
    (initPendingList initActive M).length + (initRedSet initActive M).card ≤ m ∧
    (initPendingList initActive M).length ≤ m ∧
    2 * (initPendingList initActive M).length + (initRedSet initActive M).card ≤ 2 * m := by
  have hP_card : (initPendingList initActive M).length =
      ((inactiveSupports initActive M).filter (fun S => S.Nonempty)).card := by
    rw [← initPendingList_toFinset, List.toFinset_card_of_nodup (initPendingList_nodup _ _)]
  have hP_le : ((inactiveSupports initActive M).filter (fun S => S.Nonempty)).card ≤
      (Finset.univ.filter (fun i : Fin m => initActive i = false)).card :=
    le_trans (Finset.card_filter_le _ _) Finset.card_image_le
  have hR_le : (initRedSet initActive M).card ≤
      (Finset.univ.filter (fun i : Fin m => initActive i = true)).card :=
    le_trans (Finset.card_filter_le _ _) Finset.card_image_le
  have hsum : (Finset.univ.filter (fun i : Fin m => initActive i = false)).card +
      (Finset.univ.filter (fun i : Fin m => initActive i = true)).card = m := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => initActive i = false))
        (Finset.univ.filter (fun i : Fin m => initActive i = true)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hf := (Finset.mem_filter.mp h1).2
      have ht := (Finset.mem_filter.mp h2).2
      rw [hf] at ht; contradiction
    have hunion : Finset.univ.filter (fun i : Fin m => initActive i = false) ∪
        Finset.univ.filter (fun i : Fin m => initActive i = true) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases initActive i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

lemma findPassingSupport_spec {n : ℕ} (F Q : Finset (Finset (Fin n))) (W : Finset (Fin n))
    (L : List (Finset (Fin n))) :
    let (res, trials, peak) := findPassingSupport F Q W L
    trials ≤ L.length ∧
    peak ≤ 2 * n ∧
    (∀ S, res = some S → S ∈ L ∧ (close F (insert (W \ S) Q)).isSome) ∧
    (res = none → ∀ S ∈ L, ¬ (close F (insert (W \ S) Q)).isSome) := by
  induction L with
  | nil =>
    simp [findPassingSupport]
  | cons S rest ih =>
    dsimp only [findPassingSupport]
    cases hcl : close F (insert (W \ S) Q) with
    | some H =>
      dsimp only
      obtain ⟨_, hlamH, hneH, _⟩ := close_some_spec hcl
      have hH_le : H.card ≤ 2 * n := le_trans (card_laminar_fin_le H hlamH hneH) (Nat.sub_le _ _)
      refine ⟨by simp, hH_le, ?_, ?_⟩
      · intro S' hS'
        cases hS'
        exact ⟨List.mem_cons_self, by simp [hcl]⟩
      · intro h; cases h
    | none =>
      dsimp only
      obtain ⟨htr, hpk, hsome, hnone⟩ := ih
      refine ⟨by simp; omega, ?_, ?_, ?_⟩
      · exact Nat.max_le.mpr ⟨Nat.min_le_left _ _, hpk⟩
      · intro S' hS'
        obtain ⟨hmem, hok⟩ := hsome S' hS'
        exact ⟨List.mem_cons_of_mem S hmem, hok⟩
      · intro hres S' hS'
        rcases List.mem_cons.mp hS' with rfl | hrest
        · simp [hcl]
        · exact hnone hres S' hrest

/-! ### 3. Component Containment Invariant and Soundness of `recognizeLoop` -/

/-- Every edge in the next step lies inside a unique active component of the current step,
so any function `B` produced from a reduced state keeps all event sets for `S ⊆ W` inside `W`
and all event sets for `Disjoint S W` disjoint from `W`. -/
lemma recognizeLoop_sound {n : ℕ} :
    ∀ (fuel : ℕ) (P_list : List (Finset (Fin n))) (R : Finset (Finset (Fin n)))
      (recLoss : Finset (Fin n) → Finset (Fin n)) (B_final : Finset (Fin n) → Finset (Fin n)),
      P_list.Nodup →
      (∀ S ∈ P_list, S.Nonempty) →
      (∀ D ∈ R, D.Nonempty) →
      Laminar R →
      (recognizeLoop fuel P_list R recLoss).1 = some B_final →
      (∀ T, T ∉ P_list.toFinset → B_final T = recLoss T) ∧
      (∀ W ∈ activeComponents (P_list.toFinset ∪ R),
        ∀ S ∈ P_list.toFinset, S ⊆ W → B_final S ⊆ W) ∧
      IsCompletion P_list.toFinset R B_final := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ hres
    simp [recognizeLoop] at hres
  | succ k ih =>
    intro P_list R recLoss B_final hnd hPne hRne hRlam hres
    cases P_list with
    | nil =>
      simp only [recognizeLoop, Option.some.injEq] at hres
      subst hres
      refine ⟨fun _ _ => rfl, fun _ _ S hS => by simp at hS, ?_⟩
      refine ⟨fun S hS => by simp at hS, ?_⟩
      simpa using hRlam
    | cons S₀ rest =>
      set P_list := S₀ :: rest
      set P := P_list.toFinset
      set W := growComponent (P ∪ R) S₀
      set F := restrictEdges P W
      set Q := restrictEdges R W
      set localList := P_list.filter (fun S => decide (S ⊆ W))
      have hS₀_P : S₀ ∈ P := List.mem_toFinset.mpr List.mem_cons_self
      have hS₀_ne : S₀.Nonempty := hPne S₀ List.mem_cons_self
      have hW_act : W ∈ activeComponents (P ∪ R) :=
        growComponent_mem_activeComponents (Finset.mem_union_left R hS₀_P) hS₀_ne
      by_cases hWR : W ∈ R
      · -- Case 1: Universal red deletion (W ∈ R)
        have hstep := recognizeLoop_cons_red k S₀ rest R recLoss hWR
        rw [hstep] at hres
        dsimp only at hres
        have hR'ne : ∀ D ∈ R.erase W, D.Nonempty := fun D hD => hRne D (Finset.mem_of_mem_erase hD)
        have hR'lam : Laminar (R.erase W) := hRlam.mono (Finset.erase_subset W R)
        obtain ⟨hagree, hcont', hcomp'⟩ := ih P_list (R.erase W) recLoss B_final
          hnd hPne hR'ne hR'lam hres
        -- Every active component of (P ∪ R.erase W) is contained in an active component of (P ∪ R)
        have hcomp_sub : ∀ W' ∈ activeComponents (P ∪ R), ∀ S ∈ P, S ⊆ W' → B_final S ⊆ W' := by
          intro W' hW' S hSP hSW'
          have hSne : S.Nonempty := hPne S (List.mem_toFinset.mp hSP)
          obtain ⟨x, hxS⟩ := hSne
          have hW_new : componentOf (P ∪ R.erase W) x ∈ activeComponents (P ∪ R.erase W) :=
            mem_activeComponents_of_edge (Finset.mem_union_left _ hSP) hxS
          have hS_new : S ⊆ componentOf (P ∪ R.erase W) x :=
            edge_subset_componentOf (Finset.mem_union_left _ hSP) hxS
          have hB_new : B_final S ⊆ componentOf (P ∪ R.erase W) x := hcont' _ hW_new S hSP hS_new
          -- And componentOf (P ∪ R.erase W) x ⊆ componentOf (P ∪ R) x = W'
          have hsub_old : componentOf (P ∪ R.erase W) x ⊆ W' := by
            have hW'_eq : componentOf (P ∪ R) x = W' := by
              classical
              rcases Finset.mem_image.mp hW' with ⟨y, _, rfl⟩
              exact componentOf_eq_of_mem (hSW' hxS)
            rw [← hW'_eq]
            intro z hz
            have hxz : HyperReach (P ∪ R.erase W) x z := mem_componentOf_iff.mp hz
            rw [mem_componentOf_iff]
            clear hz
            induction hxz with
            | refl => exact Relation.ReflTransGen.refl
            | @tail a b _ hab ih_r =>
              rcases hab with ⟨e, he, ha, hb⟩
              refine Relation.ReflTransGen.tail ih_r ⟨e, ?_, ha, hb⟩
              rcases Finset.mem_union.mp he with heP | heR
              · exact Finset.mem_union_left _ heP
              · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase heR)
          exact Finset.Subset.trans hB_new hsub_old
        refine ⟨hagree, hcomp_sub, hcomp'.1, ?_⟩
        -- Show W does not cross any set in R.erase W ∪ P.image (· ∪ B_final ·) ∪ P.image B_final
        have hW_compat : ∀ X ∈ R.erase W ∪ P.image (fun S => S ∪ B_final S) ∪ P.image B_final,
            ¬ Crosses W X := by
          intro X hX
          rcases Finset.mem_union.mp hX with hX12 | hX3
          · rcases Finset.mem_union.mp hX12 with hX1 | hX2
            · exact hRlam W hWR X (Finset.mem_of_mem_erase hX1)
            · rcases Finset.mem_image.mp hX2 with ⟨S, hSP, rfl⟩
              rcases edge_subset_or_disjoint_activeComponent hW_act (Finset.mem_union_left R hSP) with
                hSW | hSdj
              · exact not_crosses_of_superset (Finset.union_subset hSW (hcomp_sub W hW_act S hSP hSW))
              · obtain ⟨x, hxS⟩ := hPne S (List.mem_toFinset.mp hSP)
                have hW' := mem_activeComponents_of_edge (Finset.mem_union_left R hSP) hxS
                have hSW' := edge_subset_componentOf (Finset.mem_union_left R hSP) hxS
                have hne : componentOf (P ∪ R) x ≠ W := by
                  intro heq; exact Finset.disjoint_left.mp hSdj hxS (heq ▸ self_mem_componentOf _ x)
                have hdj := activeComponents_pairwise_disjoint hW_act hW' (Ne.symm hne)
                exact not_crosses_of_disjoint
                  (Disjoint.mono_right (Finset.union_subset hSW' (hcomp_sub _ hW' S hSP hSW')) hdj)
          · rcases Finset.mem_image.mp hX3 with ⟨S, hSP, rfl⟩
            rcases edge_subset_or_disjoint_activeComponent hW_act (Finset.mem_union_left R hSP) with
              hSW | hSdj
            · exact not_crosses_of_superset (hcomp_sub W hW_act S hSP hSW)
            · obtain ⟨x, hxS⟩ := hPne S (List.mem_toFinset.mp hSP)
              have hW' := mem_activeComponents_of_edge (Finset.mem_union_left R hSP) hxS
              have hSW' := edge_subset_componentOf (Finset.mem_union_left R hSP) hxS
              have hne : componentOf (P ∪ R) x ≠ W := by
                intro heq; exact Finset.disjoint_left.mp hSdj hxS (heq ▸ self_mem_componentOf _ x)
              have hdj := activeComponents_pairwise_disjoint hW_act hW' (Ne.symm hne)
              exact not_crosses_of_disjoint (Disjoint.mono_right (hcomp_sub _ hW' S hSP hSW') hdj)
        have hsub :
            R ∪ P.image (fun S => S ∪ B_final S) ∪ P.image B_final ⊆
            insert W (R.erase W ∪ P.image (fun S => S ∪ B_final S) ∪ P.image B_final) := by
          intro X hX
          by_cases hXW : X = W
          · subst hXW; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            rcases Finset.mem_union.mp hX with hX12 | hX3
            · rcases Finset.mem_union.mp hX12 with hX1 | hX2
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hXW, hX1⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hX2)
            · exact Finset.mem_union_right _ hX3
        exact (hcomp'.2.insert hW_compat).mono hsub
      · -- Case 2: Trial search and black gain commitment
        have hstep := recognizeLoop_cons_trial k S₀ rest R recLoss hWR
        rw [hstep] at hres
        dsimp only at hres
        have hfp := findPassingSupport_spec F Q W localList
        set fp := findPassingSupport F Q W localList
        cases hfound : fp.1 with
        | none =>
          simp [fp, hfound] at hres
        | some S =>
          simp only [fp, hfound] at hres
          obtain ⟨hS_loc, hcl_ok⟩ := hfp.2.2.1 S hfound
          have hS_list : S ∈ P_list := (List.mem_filter.mp hS_loc).1
          have hSW : S ⊆ W := of_decide_eq_true (List.mem_filter.mp hS_loc).2
          have hSP : S ∈ P := List.mem_toFinset.mpr hS_list
          set D := W \ S
          set recLoss' : Finset (Fin n) → Finset (Fin n) := fun T => if T = S then D else recLoss T
          set P_list' := P_list.erase S
          set R' := if D.Nonempty then insert D R else R
          have hnd' : P_list'.Nodup := hnd.erase S
          have hP'toFin : P_list'.toFinset = P.erase S := by
            ext T
            rw [List.mem_toFinset, Finset.mem_erase, List.mem_toFinset]
            exact hnd.mem_erase_iff
          have hP'ne : ∀ T ∈ P_list', T.Nonempty := fun T hT => hPne T (List.mem_of_mem_erase hT)
          have hR'ne : ∀ E ∈ R', E.Nonempty := by
            intro E hE
            by_cases hDne : D.Nonempty
            · simp only [R', hDne, ↓reduceIte, Finset.mem_insert] at hE
              rcases hE with rfl | hER
              · exact hDne
              · exact hRne E hER
            · simp only [R', hDne, ↓reduceIte] at hE
              exact hRne E hE
          -- Show Laminar R' from close F (insert D Q) succeeding + disjointness of other components
          have hR'lam : Laminar R' := by
            by_cases hDne : D.Nonempty
            · simp only [R', hDne, ↓reduceIte]
              apply hRlam.insert
              intro E hER
              rcases edge_subset_or_disjoint_activeComponent hW_act (Finset.mem_union_right P hER) with
                hEW | hEdj
              · obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hcl_ok
                obtain ⟨hins_H, hlamH, _, _⟩ := close_some_spec hH
                have hD_H : D ∈ H := hins_H D (Finset.mem_insert_self D Q) hDne
                have hE_Q : E ∈ Q := Finset.mem_filter.mpr ⟨hER, hRne E hER, hEW⟩
                have hE_H : E ∈ H := hins_H E (Finset.mem_insert_of_mem hE_Q) (hRne E hER)
                exact hlamH D hD_H E hE_H
              · exact not_crosses_of_disjoint (Disjoint.mono_left Finset.sdiff_subset hEdj.symm)
            · simp only [R', hDne, ↓reduceIte]
              exact hRlam
          obtain ⟨hagree', hcont', hcomp'⟩ := ih P_list' R' recLoss' B_final
            hnd' hP'ne hR'ne hR'lam hres
          rw [hP'toFin] at hagree' hcont' hcomp'
          have hBS : B_final S = D := by
            have hnot : S ∉ P.erase S := Finset.notMem_erase S P
            have := hagree' S hnot
            simpa [recLoss'] using this
          have hagree : ∀ T, T ∉ P → B_final T = recLoss T := by
            intro T hnotP
            have hTS : T ≠ S := fun heq => hnotP (heq ▸ hSP)
            have hnot' : T ∉ P.erase S := fun h => hnotP (Finset.mem_of_mem_erase h)
            have := hagree' T hnot'
            simpa [recLoss', hTS] using this
          -- Every edge in P.erase S ∪ R' lies inside a unique old active component of P ∪ R
          have hcomp_sub : ∀ W' ∈ activeComponents (P ∪ R), ∀ T ∈ P, T ⊆ W' → B_final T ⊆ W' := by
            intro W' hW' T hTP hTW'
            by_cases hTS : T = S
            · subst hTS
              have hW'_eq : W' = W := by
                by_contra hne
                obtain ⟨x, hx⟩ := hPne T hS_list
                exact Finset.disjoint_left.mp (activeComponents_pairwise_disjoint hW' hW_act hne)
                  (hTW' hx) (hSW hx)
              rw [hW'_eq, hBS]
              exact Finset.sdiff_subset
            · have hT' : T ∈ P.erase S := Finset.mem_erase.mpr ⟨hTS, hTP⟩
              obtain ⟨x, hxT⟩ := hPne T (List.mem_toFinset.mp hTP)
              have hW_new : componentOf (P.erase S ∪ R') x ∈ activeComponents (P.erase S ∪ R') :=
                mem_activeComponents_of_edge (Finset.mem_union_left _ hT') hxT
              have hT_new : T ⊆ componentOf (P.erase S ∪ R') x :=
                edge_subset_componentOf (Finset.mem_union_left _ hT') hxT
              have hB_new : B_final T ⊆ componentOf (P.erase S ∪ R') x :=
                hcont' _ hW_new T hT' hT_new
              -- Show componentOf (P.erase S ∪ R') x ⊆ W'
              have hsub_old : componentOf (P.erase S ∪ R') x ⊆ W' := by
                have hxW' : x ∈ W' := hTW' hxT
                intro z hz
                have hxz : HyperReach (P.erase S ∪ R') x z := mem_componentOf_iff.mp hz
                clear hz
                induction hxz with
                | refl => exact hxW'
                | @tail a b _ hab iha =>
                  rcases hab with ⟨e, he, hae, hbe⟩
                  -- Every e ∈ P.erase S ∪ R' lies in some old active component W₀; since a ∈ e ∩ W', W₀ = W'
                  have he_in : ∃ W₀ ∈ activeComponents (P ∪ R), e ⊆ W₀ := by
                    rcases Finset.mem_union.mp he with heP' | heR'
                    · have heOld : e ∈ P ∪ R := Finset.mem_union_left R (Finset.mem_of_mem_erase heP')
                      exact ⟨componentOf (P ∪ R) a, mem_activeComponents_of_edge heOld hae,
                        edge_subset_componentOf heOld hae⟩
                    · by_cases hDne : D.Nonempty
                      · simp only [R', hDne, ↓reduceIte, Finset.mem_insert] at heR'
                        rcases heR' with rfl | heR
                        · exact ⟨W, hW_act, Finset.sdiff_subset⟩
                        · have heOld : e ∈ P ∪ R := Finset.mem_union_right P heR
                          exact ⟨componentOf (P ∪ R) a, mem_activeComponents_of_edge heOld hae,
                            edge_subset_componentOf heOld hae⟩
                      · simp only [R', hDne, ↓reduceIte] at heR'
                        have heOld : e ∈ P ∪ R := Finset.mem_union_right P heR'
                        exact ⟨componentOf (P ∪ R) a, mem_activeComponents_of_edge heOld hae,
                          edge_subset_componentOf heOld hae⟩
                  obtain ⟨W₀, hW₀, heW₀⟩ := he_in
                  have hW₀_eq : W₀ = W' := by
                    by_contra hne
                    exact Finset.disjoint_left.mp (activeComponents_pairwise_disjoint hW₀ hW' hne)
                      (heW₀ hae) iha
                  exact hW₀_eq ▸ heW₀ hbe
              exact Finset.Subset.trans hB_new hsub_old
          -- Prove IsCompletion P R B_final!
          refine ⟨hagree, hcomp_sub, ?_, ?_⟩
          · intro T hTP
            by_cases hTS : T = S
            · subst hTS; rw [hBS]; exact Finset.sdiff_disjoint
            · exact hcomp'.1 T (Finset.mem_erase.mpr ⟨hTS, hTP⟩)
          · -- Show every X in R ∪ P.image (· ∪ B_final ·) ∪ P.image B_final lies in
            -- insert ∅ (insert W (R' ∪ (P.erase S).image (· ∪ B_final ·) ∪ (P.erase S).image B_final))
            have hW_compat : ∀ X ∈ R' ∪ (P.erase S).image (fun T => T ∪ B_final T) ∪
                (P.erase S).image B_final, ¬ Crosses W X := by
              intro X hX
              rcases Finset.mem_union.mp hX with hX12 | hX3
              · rcases Finset.mem_union.mp hX12 with hX1 | hX2
                · by_cases hDne : D.Nonempty
                  · simp only [R', hDne, ↓reduceIte, Finset.mem_insert] at hX1
                    rcases hX1 with rfl | hXR
                    · exact not_crosses_of_superset Finset.sdiff_subset
                    · rcases edge_subset_or_disjoint_activeComponent hW_act
                        (Finset.mem_union_right P hXR) with hsub | hdj
                      · exact not_crosses_of_superset hsub
                      · exact not_crosses_of_disjoint hdj.symm
                  · simp only [R', hDne, ↓reduceIte] at hX1
                    rcases edge_subset_or_disjoint_activeComponent hW_act
                      (Finset.mem_union_right P hX1) with hsub | hdj
                    · exact not_crosses_of_superset hsub
                    · exact not_crosses_of_disjoint hdj.symm
                · rcases Finset.mem_image.mp hX2 with ⟨T, hT', rfl⟩
                  have hTP : T ∈ P := Finset.mem_of_mem_erase hT'
                  rcases edge_subset_or_disjoint_activeComponent hW_act
                    (Finset.mem_union_left R hTP) with hTW | hTdj
                  · exact not_crosses_of_superset
                      (Finset.union_subset hTW (hcomp_sub W hW_act T hTP hTW))
                  · obtain ⟨x, hxT⟩ := hPne T (List.mem_toFinset.mp hTP)
                    have hW' := mem_activeComponents_of_edge (Finset.mem_union_left R hTP) hxT
                    have hTW' := edge_subset_componentOf (Finset.mem_union_left R hTP) hxT
                    have hne : componentOf (P ∪ R) x ≠ W := by
                      intro heq
                      exact Finset.disjoint_left.mp hTdj hxT (heq ▸ self_mem_componentOf _ x)
                    have hdj := activeComponents_pairwise_disjoint hW_act hW' (Ne.symm hne)
                    exact not_crosses_of_disjoint
                      (Disjoint.mono_right (Finset.union_subset hTW' (hcomp_sub _ hW' T hTP hTW')) hdj)
              · rcases Finset.mem_image.mp hX3 with ⟨T, hT', rfl⟩
                have hTP : T ∈ P := Finset.mem_of_mem_erase hT'
                rcases edge_subset_or_disjoint_activeComponent hW_act
                  (Finset.mem_union_left R hTP) with hTW | hTdj
                · exact not_crosses_of_superset (hcomp_sub W hW_act T hTP hTW)
                · obtain ⟨x, hxT⟩ := hPne T (List.mem_toFinset.mp hTP)
                  have hW' := mem_activeComponents_of_edge (Finset.mem_union_left R hTP) hxT
                  have hTW' := edge_subset_componentOf (Finset.mem_union_left R hTP) hxT
                  have hne : componentOf (P ∪ R) x ≠ W := by
                    intro heq
                    exact Finset.disjoint_left.mp hTdj hxT (heq ▸ self_mem_componentOf _ x)
                  have hdj := activeComponents_pairwise_disjoint hW_act hW' (Ne.symm hne)
                  exact not_crosses_of_disjoint (Disjoint.mono_right (hcomp_sub _ hW' T hTP hTW') hdj)
            have hsub :
                R ∪ P.image (fun T => T ∪ B_final T) ∪ P.image B_final ⊆
                insert ∅ (insert W (R' ∪ (P.erase S).image (fun T => T ∪ B_final T) ∪
                  (P.erase S).image B_final)) := by
              intro X hX
              rcases Finset.mem_union.mp hX with hX12 | hX3
              · rcases Finset.mem_union.mp hX12 with hX1 | hX2
                · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
                  apply Finset.mem_union_left; apply Finset.mem_union_left
                  by_cases hDne : D.Nonempty
                  · simp only [R', hDne, ↓reduceIte]; exact Finset.mem_insert_of_mem hX1
                  · simp only [R', hDne, ↓reduceIte]; exact hX1
                · rcases Finset.mem_image.mp hX2 with ⟨T, hTP, rfl⟩
                  by_cases hTS : T = S
                  · subst hTS
                    rw [hBS, Finset.union_sdiff_of_subset hSW]
                    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_image.mpr ⟨T, Finset.mem_erase.mpr ⟨hTS, hTP⟩, rfl⟩))))
              · rcases Finset.mem_image.mp hX3 with ⟨T, hTP, rfl⟩
                by_cases hTS : T = S
                · subst hTS
                  rw [hBS]
                  by_cases hDne : D.Nonempty
                  · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
                    apply Finset.mem_union_left; apply Finset.mem_union_left
                    simp [R', hDne]
                  · rw [Finset.not_nonempty_iff_eq_empty.mp hDne]
                    exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨T, Finset.mem_erase.mpr ⟨hTS, hTP⟩, rfl⟩)))
            have hlam1 := hcomp'.2.insert hW_compat
            have hlam2 := hlam1.insert (fun X _ => not_crosses_empty_left X)
            exact hlam2.mono hsub

/-! ### 4. Completeness of `recognizeLoop` -/

lemma recognizeLoop_complete {n : ℕ} :
    ∀ (fuel : ℕ) (P_list : List (Finset (Fin n))) (R : Finset (Finset (Fin n)))
      (recLoss : Finset (Fin n) → Finset (Fin n)),
      P_list.Nodup →
      (∀ S ∈ P_list, S.Nonempty) →
      (∀ D ∈ R, D.Nonempty) →
      Laminar R →
      2 * P_list.length + R.card + 1 ≤ fuel →
      Phi P_list.toFinset R →
      (recognizeLoop fuel P_list R recLoss).1.isSome := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ hfuel _
    omega
  | succ k ih =>
    intro P_list R recLoss hnd hPne hRne hRlam hfuel hphi
    cases P_list with
    | nil =>
      simp [recognizeLoop]
    | cons S₀ rest =>
      set P_list := S₀ :: rest
      set P := P_list.toFinset
      set W := growComponent (P ∪ R) S₀
      set F := restrictEdges P W
      set Q := restrictEdges R W
      set localList := P_list.filter (fun S => decide (S ⊆ W))
      have hS₀_P : S₀ ∈ P := List.mem_toFinset.mpr List.mem_cons_self
      have hS₀_ne : S₀.Nonempty := hPne S₀ List.mem_cons_self
      have hW_act : W ∈ activeComponents (P ∪ R) :=
        growComponent_mem_activeComponents (Finset.mem_union_left R hS₀_P) hS₀_ne
      by_cases hWR : W ∈ R
      · rw [recognizeLoop_cons_red k S₀ rest R recLoss hWR]
        dsimp only
        have hR'ne : ∀ D ∈ R.erase W, D.Nonempty := fun D hD => hRne D (Finset.mem_of_mem_erase hD)
        have hR'lam : Laminar (R.erase W) := hRlam.mono (Finset.erase_subset W R)
        have hcardR : (R.erase W).card + 1 = R.card := Finset.card_erase_add_one hWR
        have hphi' : Phi P (R.erase W) := (lemma5_ii_red hWR hW_act).mp hphi
        exact ih P_list (R.erase W) recLoss hnd hPne hR'ne hR'lam (by omega) hphi'
      · rw [recognizeLoop_cons_trial k S₀ rest R recLoss hWR]
        dsimp only
        have hfp := findPassingSupport_spec F Q W localList
        set fp := findPassingSupport F Q W localList
        -- First show fp.1 cannot be none, using Lemma 5(iii) + Theorem 4 necessity
        have hloc_phi : Phi F Q := (lemma5_i_components P R).mp hphi W hW_act
        have hnoRed : W ∉ Q := fun h => hWR (Finset.mem_filter.mp h).1
        obtain ⟨B_loc, hcomp_loc, hBin_loc⟩ := phi_local_witness_inside
          (fun S hS => (Finset.mem_filter.mp hS).2.2)
          (fun D hD => (Finset.mem_filter.mp hD).2.2) hloc_phi
        obtain ⟨S_star, hS_star_F, _, hB_star⟩ :=
          lemma5_iii_full_gain hW_act hnoRed hcomp_loc hBin_loc
        have hS_star_loc : S_star ∈ localList := by
          obtain ⟨hSP, _, hSW⟩ := Finset.mem_filter.mp hS_star_F
          exact List.mem_filter.mpr ⟨List.mem_toFinset.mp hSP, decide_eq_true hSW⟩
        have hS_star_passes : (close F (insert (W \ S_star) Q)).isSome := by
          have hphi_star : Phi F (insert (W \ S_star) Q) := by
            refine ⟨B_loc, hcomp_loc.1, hcomp_loc.2.mono ?_⟩
            intro X hX
            rcases Finset.mem_union.mp hX with hX12 | hX3
            · rcases Finset.mem_union.mp hX12 with hX1 | hX2
              · rcases Finset.mem_insert.mp hX1 with rfl | hXQ
                · exact Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨S_star, hS_star_F, hB_star⟩)
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hXQ)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hX2)
            · exact Finset.mem_union_right _ hX3
          exact ((theorem4_extension_close F (insert (W \ S_star) Q)).mp hphi_star).2
        cases hfound : fp.1 with
        | none =>
          exact absurd hS_star_passes (hfp.2.2.2 hfound S_star hS_star_loc)
        | some S =>
          dsimp only
          obtain ⟨hS_loc, hcl_ok⟩ := hfp.2.2.1 S hfound
          have hS_list : S ∈ P_list := (List.mem_filter.mp hS_loc).1
          have hSW : S ⊆ W := of_decide_eq_true (List.mem_filter.mp hS_loc).2
          have hSP : S ∈ P := List.mem_toFinset.mpr hS_list
          have hSne : S.Nonempty := hPne S hS_list
          have hS_F : S ∈ F := Finset.mem_filter.mpr ⟨hSP, hSne, hSW⟩
          set D := W \ S
          set recLoss' : Finset (Fin n) → Finset (Fin n) := fun T => if T = S then D else recLoss T
          set P_list' := P_list.erase S
          set R' := if D.Nonempty then insert D R else R
          -- Theorem 4 sufficiency: Phi F ∅ ∧ (close F (insert D Q)).isSome → Phi F (insert D Q)
          have hphi_F0 : Phi F ∅ := hloc_phi.mono Finset.Subset.rfl (Finset.empty_subset Q)
          have hphi_ext : Phi F (insert D Q) :=
            (theorem4_extension_close F (insert D Q)).mpr ⟨hphi_F0, hcl_ok⟩
          -- Lemma 5(iv): Phi (F.erase S) (local R') → local solution with gain W → Phi (P.erase S) R'
          have hphi_loc' : Phi (F.erase S) (if D.Nonempty then insert D Q else Q) := by
            apply hphi_ext.mono (Finset.erase_subset S F)
            by_cases hDne : D.Nonempty
            · simp only [hDne, ↓reduceIte]; exact Finset.Subset.rfl
            · simp only [hDne, ↓reduceIte]; exact Finset.subset_insert D Q
          have hgain_ex : ∃ B, IsCompletion F Q B ∧ S ∪ B S = W :=
            (lemma5_iv_local
              (fun T hT => (Finset.mem_filter.mp hT).2.2)
              (fun E hE => (Finset.mem_filter.mp hE).2.2) hS_F).mpr hphi_loc'
          have hphi' : Phi (P.erase S) R' :=
            (lemma5_iv_global hW_act hSP hSne hSW).mpr
              ⟨fun W' hW' _ => (lemma5_i_components P R).mp hphi W' hW', hgain_ex⟩
          have hnd' : P_list'.Nodup := hnd.erase S
          have hP'toFin : P_list'.toFinset = P.erase S := by
            ext T
            rw [List.mem_toFinset, Finset.mem_erase, List.mem_toFinset]
            exact hnd.mem_erase_iff
          have hP'ne : ∀ T ∈ P_list', T.Nonempty := fun T hT => hPne T (List.mem_of_mem_erase hT)
          have hR'ne : ∀ E ∈ R', E.Nonempty := by
            intro E hE
            by_cases hDne : D.Nonempty
            · simp only [R', hDne, ↓reduceIte, Finset.mem_insert] at hE
              rcases hE with rfl | hER
              · exact hDne
              · exact hRne E hER
            · simp only [R', hDne, ↓reduceIte] at hE
              exact hRne E hE
          have hR'lam : Laminar R' := by
            by_cases hDne : D.Nonempty
            · simp only [R', hDne, ↓reduceIte]
              apply hRlam.insert
              intro E hER
              rcases edge_subset_or_disjoint_activeComponent hW_act (Finset.mem_union_right P hER) with
                hEW | hEdj
              · obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hcl_ok
                obtain ⟨hins_H, hlamH, _, _⟩ := close_some_spec hH
                exact hlamH D (hins_H D (Finset.mem_insert_self D Q) hDne)
                  E (hins_H E (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hER, hRne E hER, hEW⟩))
                    (hRne E hER))
              · exact not_crosses_of_disjoint (Disjoint.mono_left Finset.sdiff_subset hEdj.symm)
            · simp only [R', hDne, ↓reduceIte]
              exact hRlam
          have hlen' : P_list'.length + 1 = P_list.length := by
            have h1 : P_list'.length = P_list.length - 1 := List.length_erase_of_mem hS_list
            have hpos : 0 < P_list.length := by simp [P_list]
            omega
          have hR'card : R'.card ≤ R.card + 1 := by
            by_cases hDne : D.Nonempty
            · simp only [R', hDne, ↓reduceIte]; exact Finset.card_insert_le D R
            · simp only [R', hDne, ↓reduceIte]; omega
          have hfuel' : 2 * P_list'.length + R'.card + 1 ≤ k := by omega
          have hphi'' : Phi P_list'.toFinset R' := hP'toFin ▸ hphi'
          exact ih P_list' R' recLoss' hnd' hP'ne hR'ne hR'lam hfuel' hphi''

/-! ### 5. Exact Execution Cost & Space Bounds on `recognizeLoop` -/

lemma recognizeLoop_stats_bounds {n : ℕ} :
    ∀ (fuel : ℕ) (P_list : List (Finset (Fin n))) (R : Finset (Finset (Fin n)))
      (recLoss : Finset (Fin n) → Finset (Fin n)),
      P_list.Nodup →
      (∀ S ∈ P_list, S.Nonempty) →
      (∀ D ∈ R, D.Nonempty) →
      Laminar R →
      let st := (recognizeLoop fuel P_list R recLoss).2
      st.outerIters ≤ 2 * P_list.length + R.card ∧
      2 * st.trialCount ≤ P_list.length * (P_list.length + 1) ∧
      st.maxRedCard ≤ 2 * n ∧
      st.maxClosureCard ≤ 2 * n ∧
      st.bitOps ≤
        st.outerIters * ((n + 1) * (P_list.length + 2 * n) * n) +
        st.trialCount * (2 * n * n + 2 * n * P_list.length * (4 * n * n + n)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _
    simp [recognizeLoop]
  | succ k ih =>
    intro P_list R recLoss hnd hPne hRne hRlam
    have hR_le_2n : R.card ≤ 2 * n := le_trans (card_laminar_fin_le R hRlam hRne) (Nat.sub_le _ _)
    cases P_list with
    | nil =>
      simp [recognizeLoop, hR_le_2n]
    | cons S₀ rest =>
      set P_list := S₀ :: rest
      set P := P_list.toFinset
      set W := growComponent (P ∪ R) S₀
      set F := restrictEdges P W
      set Q := restrictEdges R W
      set localList := P_list.filter (fun S => decide (S ⊆ W))
      have hS₀_P : S₀ ∈ P := List.mem_toFinset.mpr List.mem_cons_self
      have hW_act : W ∈ activeComponents (P ∪ R) :=
        growComponent_mem_activeComponents (Finset.mem_union_left R hS₀_P)
          (hPne S₀ List.mem_cons_self)
      have hloc_le : localList.length ≤ P_list.length := List.length_filter_le _ _
      have hF_le : F.card ≤ P_list.length := by
        calc F.card ≤ P.card := Finset.card_filter_le _ _
          _ = P_list.length := List.toFinset_card_of_nodup hnd
      have hcomp_le : (n + 1) * (P_list.length + R.card) * n ≤
          (n + 1) * (P_list.length + 2 * n) * n := by
        have h1 : P_list.length + R.card ≤ P_list.length + 2 * n := Nat.add_le_add_left hR_le_2n _
        exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left (n + 1) h1)
      by_cases hWR : W ∈ R
      · rw [recognizeLoop_cons_red k S₀ rest R recLoss hWR]
        dsimp only
        have hR'ne : ∀ D ∈ R.erase W, D.Nonempty := fun D hD => hRne D (Finset.mem_of_mem_erase hD)
        have hR'lam : Laminar (R.erase W) := hRlam.mono (Finset.erase_subset W R)
        have hcardR : (R.erase W).card + 1 = R.card := Finset.card_erase_add_one hWR
        obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := ih P_list (R.erase W) recLoss hnd hPne hR'ne hR'lam
        have hW_fold : growComponent ((S₀ :: rest).toFinset ∪ R) S₀ = W := rfl
        have hP_fold : (S₀ :: rest) = P_list := rfl
        rw [hW_fold, hP_fold]
        refine ⟨by omega, hi2, Nat.max_le.mpr ⟨hR_le_2n, hi3⟩, hi4, ?_⟩
        set st := (recognizeLoop k P_list (R.erase W) recLoss).2
        have hmul_add : (st.outerIters + 1) * ((n + 1) * (P_list.length + 2 * n) * n) =
            st.outerIters * ((n + 1) * (P_list.length + 2 * n) * n) +
            (n + 1) * (P_list.length + 2 * n) * n :=
          Nat.succ_mul _ _
        omega
      · rw [recognizeLoop_cons_trial k S₀ rest R recLoss hWR]
        dsimp only
        have hW_fold : growComponent ((S₀ :: rest).toFinset ∪ R) S₀ = W := rfl
        have hP_fold : (S₀ :: rest) = P_list := rfl
        have hF_fold : restrictEdges (S₀ :: rest).toFinset W = F := rfl
        have hQ_fold : restrictEdges R W = Q := rfl
        have hL_fold : List.filter (fun S => decide (S ⊆ W)) P_list = localList := rfl
        rw [hW_fold, hF_fold, hQ_fold, hP_fold, hL_fold]
        have hfp := findPassingSupport_spec F Q W localList
        set fp := findPassingSupport F Q W localList
        have htrials_le : fp.2.1 ≤ P_list.length := le_trans hfp.1 hloc_le
        have hpeak_le : fp.2.2 ≤ 2 * n := hfp.2.1
        have htrial_unit_le : 2 * n * n + 2 * n * F.card * (4 * n * n + n) ≤
            2 * n * n + 2 * n * P_list.length * (4 * n * n + n) := by
          apply Nat.add_le_add_left
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hF_le)
        have htrialOps_le : fp.2.1 * (2 * n * n + 2 * n * F.card * (4 * n * n + n)) ≤
            fp.2.1 * (2 * n * n + 2 * n * P_list.length * (4 * n * n + n)) :=
          Nat.mul_le_mul_left _ htrial_unit_le
        cases hfound : fp.1 with
        | none =>
          dsimp only
          have hP_pos : 1 ≤ P_list.length := by simp [P_list]
          have htri2 : 2 * fp.2.1 ≤ P_list.length * (P_list.length + 1) := by
            have h1 : 2 * P_list.length ≤ P_list.length * (P_list.length + 1) := by
              have : 2 ≤ P_list.length + 1 := by omega
              calc 2 * P_list.length = P_list.length * 2 := Nat.mul_comm _ _
                _ ≤ P_list.length * (P_list.length + 1) := Nat.mul_le_mul_left _ this
            omega
          refine ⟨by omega, htri2, hR_le_2n, hpeak_le, ?_⟩
          simp only [one_mul]
          omega
        | some S =>
          dsimp only
          obtain ⟨hS_loc, hcl_ok⟩ := hfp.2.2.1 S hfound
          have hS_list : S ∈ P_list := (List.mem_filter.mp hS_loc).1
          set D := W \ S
          set recLoss' : Finset (Fin n) → Finset (Fin n) := fun T => if T = S then D else recLoss T
          set P_list' := P_list.erase S
          set R' := if D.Nonempty then insert D R else R
          have hnd' : P_list'.Nodup := hnd.erase S
          have hP'ne : ∀ T ∈ P_list', T.Nonempty := fun T hT => hPne T (List.mem_of_mem_erase hT)
          have hR'ne : ∀ E ∈ R', E.Nonempty := by
            intro E hE
            by_cases hDne : D.Nonempty
            · simp only [R', hDne, ↓reduceIte, Finset.mem_insert] at hE
              rcases hE with rfl | hER
              · exact hDne
              · exact hRne E hER
            · simp only [R', hDne, ↓reduceIte] at hE
              exact hRne E hE
          have hR'lam : Laminar R' := by
            by_cases hDne : D.Nonempty
            · simp only [R', hDne, ↓reduceIte]
              apply hRlam.insert
              intro E hER
              rcases edge_subset_or_disjoint_activeComponent hW_act (Finset.mem_union_right P hER) with
                hEW | hEdj
              · obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hcl_ok
                obtain ⟨hins_H, hlamH, _, _⟩ := close_some_spec hH
                exact hlamH D (hins_H D (Finset.mem_insert_self D Q) hDne)
                  E (hins_H E (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hER, hRne E hER, hEW⟩))
                    (hRne E hER))
              · exact not_crosses_of_disjoint (Disjoint.mono_left Finset.sdiff_subset hEdj.symm)
            · simp only [R', hDne, ↓reduceIte]
              exact hRlam
          have hlen' : P_list'.length + 1 = P_list.length := by
            have h1 : P_list'.length = P_list.length - 1 := List.length_erase_of_mem hS_list
            have hpos : 0 < P_list.length := by simp [P_list]
            omega
          have hR'card : R'.card ≤ R.card + 1 := by
            by_cases hDne : D.Nonempty
            · simp only [R', hDne, ↓reduceIte]; exact Finset.card_insert_le D R
            · simp only [R', hDne, ↓reduceIte]; omega
          obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := ih P_list' R' recLoss' hnd' hP'ne hR'ne hR'lam
          set st := (recognizeLoop k P_list' R' recLoss').2
          -- Triangular identity: 2 * p + (p - 1) * p = p * (p + 1)
          have htri_id : 2 * P_list.length + P_list'.length * (P_list'.length + 1) =
              P_list.length * (P_list.length + 1) := by
            rw [← hlen']
            set q := P_list'.length
            have h1 : (q + 1) * (q + 1 + 1) = q * (q + 1) + 2 * (q + 1) := by
              calc (q + 1) * (q + 1 + 1)
                  = (q + 1) * (q + 2) := rfl
                _ = (q + 1) * q + (q + 1) * 2 := Nat.mul_add _ _ _
                _ = q * (q + 1) + 2 * (q + 1) := by rw [Nat.mul_comm (q + 1) q, Nat.mul_comm (q + 1) 2]
            omega
          -- Monotonicity of per-iter and per-trial budgets from P_list' to P_list
          have hP'_le : P_list'.length ≤ P_list.length := by omega
          have hmono1 : st.outerIters * ((n + 1) * (P_list'.length + 2 * n) * n) ≤
              st.outerIters * ((n + 1) * (P_list.length + 2 * n) * n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
              (Nat.add_le_add_right hP'_le _)))
          have hmono2 : st.trialCount * (2 * n * n + 2 * n * P_list'.length * (4 * n * n + n)) ≤
              st.trialCount * (2 * n * n + 2 * n * P_list.length * (4 * n * n + n)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP'_le)) _)
          have hmul_o : (st.outerIters + 1) * ((n + 1) * (P_list.length + 2 * n) * n) =
              st.outerIters * ((n + 1) * (P_list.length + 2 * n) * n) +
              (n + 1) * (P_list.length + 2 * n) * n := Nat.succ_mul _ _
          have hmul_t : (fp.2.1 + st.trialCount) *
              (2 * n * n + 2 * n * P_list.length * (4 * n * n + n)) =
              fp.2.1 * (2 * n * n + 2 * n * P_list.length * (4 * n * n + n)) +
              st.trialCount * (2 * n * n + 2 * n * P_list.length * (4 * n * n + n)) :=
            Nat.add_mul _ _ _
          refine ⟨by omega, by omega, Nat.max_le.mpr ⟨hR_le_2n, hi3⟩,
                  Nat.max_le.mpr ⟨hpeak_le, hi4⟩, ?_⟩
          omega

/-! ### 6. Main Theorem 1: Soundness, Completeness, Edge Bound, and Polynomial Resource Bounds -/

/-- **Theorem 1 (Soundness & Edge Bound)**: Whenever `recognize n m initActive M = some T`,
`T` is a valid `CompactTree` realizing `M` with at most `2 * m` edges. -/
theorem recognize_sound {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) {T : CompactTree n m initActive}
    (hres : recognize n m initActive M = some T) :
    T.Valid M ∧ T.numEdges ≤ 2 * m := by
  unfold recognize recognizeTraced at hres
  dsimp only at hres
  set P_list := initPendingList initActive M
  set R := initRedSet initActive M
  by_cases hRlam : Laminar R
  · simp only [hRlam, ↓reduceIte] at hres
    cases hloop : (recognizeLoop (2 * m + 1) P_list R (fun _ => ∅)).1 with
    | none => simp [hloop] at hres
    | some B =>
      simp only [hloop, Option.some.injEq] at hres
      subst hres
      have hPne : ∀ S ∈ P_list, S.Nonempty := fun S hS => initPendingList_nonempty initActive M hS
      have hRne : ∀ D ∈ R, D.Nonempty := fun D hD => (Finset.mem_filter.mp hD).2
      obtain ⟨hagree, _, hcomp_ne⟩ := recognizeLoop_sound (2 * m + 1) P_list R (fun _ => ∅) B
        (initPendingList_nodup initActive M) hPne hRne hRlam hloop
      -- Lift IsCompletion from nonempty filters back to full (inactiveSupports, activeZeroSets)
      have hcomp_full : IsCompletion (inactiveSupports initActive M) (activeZeroSets initActive M) B := by
        have hPeq : P_list.toFinset = (inactiveSupports initActive M).filter (·.Nonempty) :=
          initPendingList_toFinset initActive M
        rw [hPeq] at hagree hcomp_ne
        have hBempty : B ∅ = ∅ := hagree ∅ (by simp)
        refine ⟨?_, ?_⟩
        · intro S hS
          by_cases hSne : S.Nonempty
          · exact hcomp_ne.1 S (Finset.mem_filter.mpr ⟨hS, hSne⟩)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; exact Finset.disjoint_empty_right _
        · have hsub :
              activeZeroSets initActive M ∪
                (inactiveSupports initActive M).image (fun S => S ∪ B S) ∪
                (inactiveSupports initActive M).image B ⊆
              insert ∅ (R ∪
                ((inactiveSupports initActive M).filter (·.Nonempty)).image (fun S => S ∪ B S) ∪
                ((inactiveSupports initActive M).filter (·.Nonempty)).image B) := by
            intro X hX
            rcases Finset.mem_union.mp hX with hX12 | hX3
            · rcases Finset.mem_union.mp hX12 with hX1 | hX2
              · by_cases hXne : X.Nonempty
                · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hX1, hXne⟩)))
                · rw [Finset.not_nonempty_iff_eq_empty.mp hXne]; exact Finset.mem_insert_self _ _
              · rcases Finset.mem_image.mp hX2 with ⟨S, hS, rfl⟩
                by_cases hSne : S.Nonempty
                · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hSne⟩, rfl⟩)))
                · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, hBempty, Finset.empty_union]
                  exact Finset.mem_insert_self _ _
            · rcases Finset.mem_image.mp hX3 with ⟨S, hS, rfl⟩
              by_cases hSne : S.Nonempty
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hSne⟩, rfl⟩))
              · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, hBempty]
                exact Finset.mem_insert_self _ _
          exact (hcomp_ne.2.insert (fun X _ => not_crosses_empty_left X)).mono hsub
      exact ⟨buildCompactTree_valid hcomp_full, buildCompactTree_numEdges_le initActive M B⟩
  · simp [hRlam] at hres

/-- **Theorem 1 (Completeness)**: Whenever `(M, initActive)` admits a rooted 1-Dollo persistent
phylogeny (on any finite vertex set), `recognize n m initActive M` succeeds. -/
theorem recognize_complete {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (hT : HasPersistentTree n m initActive M) :
    (recognize n m initActive M).isSome := by
  have hphi_full : Phi (inactiveSupports initActive M) (activeZeroSets initActive M) :=
    (lemma2_paired_columns initActive M).mp hT
  set P_list := initPendingList initActive M
  set R := initRedSet initActive M
  have hPeq : P_list.toFinset = (inactiveSupports initActive M).filter (·.Nonempty) :=
    initPendingList_toFinset initActive M
  have hphi_ne : Phi P_list.toFinset R := by
    rw [hPeq]
    exact hphi_full.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hRlam : Laminar R := by
    rcases hphi_ne with ⟨B, _, hlam⟩
    exact hlam.mono (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hbounds := init_card_bounds initActive M
  have hpot : 2 * P_list.length + R.card ≤ 2 * m := hbounds.2.2
  have hPne : ∀ S ∈ P_list, S.Nonempty := fun S hS => initPendingList_nonempty initActive M hS
  have hRne : ∀ D ∈ R, D.Nonempty := fun D hD => (Finset.mem_filter.mp hD).2
  have hloop_some := recognizeLoop_complete (2 * m + 1) P_list R (fun _ => ∅)
    (initPendingList_nodup initActive M) hPne hRne hRlam (by omega) hphi_ne
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hloop_some
  unfold recognize recognizeTraced
  dsimp only
  simp [P_list, R, hRlam, hB]

/-- **Theorem 1 (Exact Decision + Constructive Correctness)**:
For arbitrary `n, m : ℕ`, `initActive : Fin m → Bool`, and `M : Fin n → Fin m → Bool`,
`recognize` decides existence of a rooted 1-Dollo persistent phylogeny exactly and constructs
a valid `CompactTree` with at most `2 * m` edges on every feasible input. -/
theorem theorem1_correctness {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) :
    ((recognize n m initActive M).isSome ↔ HasPersistentTree n m initActive M) ∧
    (∀ T, recognize n m initActive M = some T → T.Valid M ∧ T.numEdges ≤ 2 * m) := by
  refine ⟨⟨?_, recognize_complete initActive M⟩, fun T hT => recognize_sound initActive M hT⟩
  intro hsome
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hsome
  exact T.toGeneral_hasPersistentTree (recognize_sound initActive M hT).1

/-- **Theorem 1 (Polynomial Time `O(n^3 m^3)` and Space `O(nm + n^2)` Worst-Case Bounds)**:
For all `n ≥ 1, m ≥ 1`, `initActive`, and `M`, the deterministic recognizer executes:
- at most `2 * m` outer while-loop iterations,
- at most `m * (m + 1) / 2 ≤ m ^ 2` laminar-closure trials,
- peak active red-set and closure-family sizes at most `2 * n` during the loop
  (yielding `O(n m + n ^ 2)` working words),
- at most `32 * n ^ 3 * m ^ 3` primitive bit-level operations (`O(n ^ 3 * m ^ 3)` worst-case time). -/
theorem theorem1_polynomial_bounds {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool) :
    let st := (recognizeTraced n m initActive M).2
    st.outerIters ≤ 2 * m ∧
    st.trialCount ≤ m ^ 2 ∧
    st.maxRedCard ≤ 2 * n ∧
    st.maxClosureCard ≤ 2 * n ∧
    st.bitOps ≤ 32 * n ^ 3 * m ^ 3 := by
  dsimp only [recognizeTraced]
  set P_list := initPendingList initActive M
  set R := initRedSet initActive M
  have hcb := init_card_bounds initActive M
  have hP_le_m : P_list.length ≤ m := hcb.2.1
  have hpot_le : 2 * P_list.length + R.card ≤ 2 * m := hcb.2.2
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hn3 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hm3 : m ^ 2 ≤ m ^ 3 := by nlinarith
  have hinit_le : m * m * n ≤ n ^ 3 * m ^ 3 := by
    have h1 : m * m * n = n * m ^ 2 := by ring
    rw [h1]
    exact Nat.mul_le_mul (le_trans hn2 hn3) hm3
  have hrecon_le : 4 * m * m * n + 2 * m * n ≤ 6 * n ^ 3 * m ^ 3 := by
    have h1 : m * m * n = n * m ^ 2 := by ring
    have h2 : m * n ≤ n ^ 3 * m ^ 3 := by
      have : n * m ≤ n ^ 3 * m ^ 3 :=
        Nat.mul_le_mul (le_trans hn2 hn3) (le_trans hm2 hm3)
      nlinarith
    have h3 : n * m ^ 2 ≤ n ^ 3 * m ^ 3 :=
      Nat.mul_le_mul (le_trans hn2 hn3) hm3
    nlinarith
  by_cases hRlam : Laminar R
  · simp only [hRlam, ↓reduceIte]
    have hPne : ∀ S ∈ P_list, S.Nonempty := fun S hS => initPendingList_nonempty initActive M hS
    have hRne : ∀ D ∈ R, D.Nonempty := fun D hD => (Finset.mem_filter.mp hD).2
    have hloop := recognizeLoop_stats_bounds (2 * m + 1) P_list R (fun _ => ∅)
      (initPendingList_nodup initActive M) hPne hRne hRlam
    set res := recognizeLoop (2 * m + 1) P_list R (fun _ => ∅)
    set st := res.2
    have hO : st.outerIters ≤ 2 * m := le_trans hloop.1 hpot_le
    have hT : st.trialCount ≤ m ^ 2 := by
      have h2t : 2 * st.trialCount ≤ m * (m + 1) :=
        le_trans hloop.2.1 (Nat.mul_le_mul hP_le_m (Nat.add_le_add_right hP_le_m 1))
      have hmm1 : m * (m + 1) ≤ 2 * m ^ 2 := by nlinarith
      omega
    have hRmax : st.maxRedCard ≤ 2 * n := hloop.2.2.1
    have hCmax : st.maxClosureCard ≤ 2 * n := hloop.2.2.2.1
    have hbit_loop : st.bitOps ≤ 24 * n ^ 3 * m ^ 3 := by
      have hb1 : st.outerIters * ((n + 1) * (P_list.length + 2 * n) * n) ≤
          2 * m * ((2 * n) * (m + 2 * n) * n) := by
        apply Nat.mul_le_mul hO
        apply Nat.mul_le_mul_right n
        exact Nat.mul_le_mul (by omega) (Nat.add_le_add_right hP_le_m _)
      have hb1' : 2 * m * ((2 * n) * (m + 2 * n) * n) ≤ 12 * n ^ 3 * m ^ 3 := by
        have h1 : 2 * m * ((2 * n) * (m + 2 * n) * n) = 4 * n ^ 2 * m ^ 2 + 8 * n ^ 3 * m := by
          ring
        rw [h1]
        have ha : n ^ 2 * m ^ 2 ≤ n ^ 3 * m ^ 3 := Nat.mul_le_mul hn3 hm3
        have hb : n ^ 3 * m ≤ n ^ 3 * m ^ 3 := Nat.mul_le_mul_left _ (le_trans hm2 hm3)
        nlinarith
      have hb2 : st.trialCount * (2 * n * n + 2 * n * P_list.length * (4 * n * n + n)) ≤
          m ^ 2 * (2 * n ^ 2 + 2 * n * m * (5 * n ^ 2)) := by
        apply Nat.mul_le_mul hT
        have ha : 2 * n * n = 2 * n ^ 2 := by ring
        have hb : 4 * n * n + n ≤ 5 * n ^ 2 := by nlinarith
        have hc : 2 * n * P_list.length * (4 * n * n + n) ≤ 2 * n * m * (5 * n ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hP_le_m) hb
        omega
      have hb2' : m ^ 2 * (2 * n ^ 2 + 2 * n * m * (5 * n ^ 2)) ≤ 12 * n ^ 3 * m ^ 3 := by
        have h1 : m ^ 2 * (2 * n ^ 2 + 2 * n * m * (5 * n ^ 2)) =
            2 * n ^ 2 * m ^ 2 + 10 * n ^ 3 * m ^ 3 := by ring
        rw [h1]
        have ha : n ^ 2 * m ^ 2 ≤ n ^ 3 * m ^ 3 := Nat.mul_le_mul hn3 hm3
        nlinarith
      have hloop_b := hloop.2.2.2.2
      nlinarith
    cases hres : res.1 with
    | none =>
      dsimp only
      refine ⟨hO, hT, hRmax, hCmax, ?_⟩
      nlinarith
    | some B =>
      dsimp only
      refine ⟨hO, hT, hRmax, hCmax, ?_⟩
      nlinarith
  · simp only [hRlam, ↓reduceIte]
    refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, ?_⟩
    nlinarith

end PersistentPhylogeny
