module

public import PersistentPhylogeny.MainTheorem
public import PersistentPhylogeny.SpecGate

@[expose] public section

/-! The bundle has no parameters. Each named projection is proved from the indicated
implementation theorem. The equalities repeat the quantified statements at the audit boundary. -/

namespace PersistentPhylogeny.Audit

section
open Counterexamples

theorem theorem1_main_rfl :
    SpecGate.Theorem1Stmt =
    (∃ (alg : ∀ (n m : ℕ) (initActive : Fin m → Bool),
      (Fin n → Fin m → Bool) → Option (CompactTree n m initActive)),
    ∀ (n m : ℕ) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
      ((alg n m initActive M).isSome ↔ HasPersistentTree n m initActive M) ∧
      (∀ T : CompactTree n m initActive, alg n m initActive M = some T →
        T.Valid M ∧ T.numEdges ≤ 2 * m)) := rfl

theorem theorem1_main : SpecGate.Theorem1Stmt :=
  @MainTheorem.theorem1_main

theorem theorem1_zero_root_rfl :
    SpecGate.Theorem1ZeroRootStmt =
    (∃ (alg : ∀ (n m : ℕ), (Fin n → Fin m → Bool) →
      Option (CompactTree n m (fun _ => false))),
    ∀ (n m : ℕ) (M : Fin n → Fin m → Bool),
      ((alg n m M).isSome ↔ HasZeroRootPersistentTree n m M) ∧
      (∀ T : CompactTree n m (fun _ => false), alg n m M = some T →
        T.Valid M ∧ T.numEdges ≤ 2 * m)) := rfl

theorem theorem1_zero_root : SpecGate.Theorem1ZeroRootStmt :=
  @MainTheorem.theorem1_zero_root

theorem theorem1_full_polytime_rfl :
    SpecGate.theorem1_full_polytimeStmt =
    (∀ {n m : ℕ} (_hn : 1 ≤ n) (_hm : 1 ≤ m) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
    ((recognize n m initActive M).isSome ↔ HasPersistentTree n m initActive M) ∧
    (∀ T, recognize n m initActive M = some T → T.Valid M ∧ T.numEdges ≤ 2 * m) ∧
    let st := (recognizeTraced n m initActive M).2
    st.outerIters ≤ 2 * m ∧
    st.trialCount ≤ m ^ 2 ∧
    st.maxRedCard ≤ 2 * n ∧
    st.maxClosureCard ≤ 2 * n ∧
    st.bitOps ≤ 32 * n ^ 3 * m ^ 3) := rfl

theorem theorem1_full_polytime : SpecGate.theorem1_full_polytimeStmt :=
  @MainTheorem.theorem1_full_polytime

theorem lemma2_main_rfl :
    SpecGate.Lemma2Stmt =
    (∀ (n m : ℕ) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
    HasPersistentTree n m initActive M ↔
      Phi (inactiveSupports initActive M) (activeZeroSets initActive M)) := rfl

theorem lemma2_main : SpecGate.Lemma2Stmt :=
  @MainTheorem.lemma2_main

theorem lemma3_main_rfl :
    SpecGate.Lemma3Stmt =
    (∀ (n : ℕ) (F Q : Finset (Finset (Fin n))) (B : Finset (Fin n) → Finset (Fin n)),
    IsCompletion F Q B →
    ∀ D ∈ Q, ∀ S ∈ F, Crosses D S → S ∪ B S = D ∪ S ∧ B S = D \ S) := rfl

theorem lemma3_main : SpecGate.Lemma3Stmt :=
  @MainTheorem.lemma3_main

theorem laminar_card_bound_main_rfl :
    SpecGate.laminar_card_bound_mainStmt =
    (∀ (n : ℕ) (H : Finset (Finset (Fin n))) (_hlam : Laminar H) (_hne : ∀ A ∈ H, A.Nonempty),
    H.card ≤ 2 * n - 1) := rfl

theorem laminar_card_bound_main : SpecGate.laminar_card_bound_mainStmt :=
  @MainTheorem.laminar_card_bound_main

theorem theorem4_main_rfl :
    SpecGate.Theorem4Stmt =
    (∀ (n : ℕ) (F Q : Finset (Finset (Fin n))),
    Phi F Q ↔ Phi F ∅ ∧ HasLaminarClosure F Q) := rfl

theorem theorem4_main : SpecGate.Theorem4Stmt :=
  @MainTheorem.theorem4_main

theorem theorem4_close_main_rfl :
    SpecGate.theorem4_close_mainStmt =
    (∀ (n : ℕ) (F Q : Finset (Finset (Fin n))),
    Phi F Q ↔ Phi F ∅ ∧ (close F Q).isSome) := rfl

theorem theorem4_close_main : SpecGate.theorem4_close_mainStmt :=
  @MainTheorem.theorem4_close_main

theorem corollary6_main_rfl :
    SpecGate.Corollary6Stmt =
    (∀ (n : ℕ) (P R : Finset (Finset (Fin n))),
    HasRedBlackReduction P R ↔ Phi P R) := rfl

theorem corollary6_main : SpecGate.Corollary6Stmt :=
  @MainTheorem.corollary6_main

theorem lemma7_main_rfl :
    SpecGate.lemma7_mainStmt =
    (∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hW : W ∈ activeComponents (P ∪ R)) (_hnoBlack : W ∉ restrictEdges P W) (_hnoRed : W ∉ restrictEdges R W) (_hphi : Phi (restrictEdges P W) (restrictEdges R W)),
    ∃ B : Finset (Fin n) → Finset (Fin n),
      IsCompletion (restrictEdges P W) (restrictEdges R W) B ∧
      (∀ S ∈ restrictEdges P W, B S ⊆ W) ∧
      ∃ x₀ ∈ W,
        let q := ordinarySignature (restrictEdges P W) x₀
        q.Nonempty ∧
        (∀ y ∈ W, (ordinarySignature (restrictEdges P W) y).Nonempty →
          ordinarySignature (restrictEdges P W) y ⊆ q →
          ordinarySignature (restrictEdges P W) y = q) ∧
        (∀ S ∈ q, S ∪ B S = W)) := rfl

theorem lemma7_main : SpecGate.lemma7_mainStmt :=
  @MainTheorem.lemma7_main

theorem two_sweep_necessity_main_rfl :
    SpecGate.two_sweep_necessity_mainStmt =
    (let F := Finset.univ.image fiveRowSupports
    let D0 : Finset (Fin 5) := {2, 4}
    let H1 := ({D0} : Finset (Finset (Fin 5))) ∪ forcedSets F {D0}
    HasZeroRootPersistentTree 5 4 (matrixOfSupports fiveRowSupports) ∧
    Laminar H1 ∧ H1.card = 5 ∧ close F {D0} = none) := rfl

theorem two_sweep_necessity_main : SpecGate.two_sweep_necessity_mainStmt :=
  @MainTheorem.two_sweep_necessity_main

theorem prop74_4x3_main_rfl :
    SpecGate.prop74_4x3_mainStmt =
    (HasZeroRootPersistentTree 4 3 (matrixOfSupports tiny4x3Supports) ∧
    Phi ({({1, 3} : Finset (Fin 4)), {2, 3}}) {({3} : Finset (Fin 4))} ∧
    Phi ({({2, 3} : Finset (Fin 4))}) {({3} : Finset (Fin 4)), {2}} ∧
    Phi ({({1, 3} : Finset (Fin 4))}) {({3} : Finset (Fin 4)), {1}}) := rfl

theorem prop74_4x3_main : SpecGate.prop74_4x3_mainStmt :=
  @MainTheorem.prop74_4x3_main

theorem prop74_6x4_main_rfl :
    SpecGate.prop74_6x4_mainStmt =
    (HasZeroRootPersistentTree 6 4 (matrixOfSupports sixRowSupports) ∧
    (∀ i, Disjoint (sixRowLosses1 i) (sixRowSupports i)) ∧
    Laminar (Finset.univ.image (fun i => sixRowSupports i ∪ sixRowLosses1 i) ∪
      Finset.univ.image sixRowLosses1) ∧
    (∀ i, Disjoint (sixRowLosses2 i) (sixRowSupports i)) ∧
    Laminar (Finset.univ.image (fun i => sixRowSupports i ∪ sixRowLosses2 i) ∪
      Finset.univ.image sixRowLosses2)) := rfl

theorem prop74_6x4_main : SpecGate.prop74_6x4_mainStmt :=
  @MainTheorem.prop74_6x4_main

theorem shortcut_5x5_6x6_main_rfl :
    SpecGate.shortcut_5x5_6x6_mainStmt =
    (HasZeroRootPersistentTree 5 5 (matrixOfSupports shortcut5x5Supports) ∧
    HasZeroRootPersistentTree 6 6 (matrixOfSupports shortcut6x6Supports)) := rfl

theorem shortcut_5x5_6x6_main : SpecGate.shortcut_5x5_6x6_mainStmt :=
  @MainTheorem.shortcut_5x5_6x6_main

theorem infeasible_path_red123_main_rfl :
    SpecGate.infeasible_path_red123_mainStmt =
    (¬ Phi ({({0, 1} : Finset (Fin 4)), {0, 3}, {2, 3}}) {({0, 1, 2} : Finset (Fin 4))}) := rfl

theorem infeasible_path_red123_main : SpecGate.infeasible_path_red123_mainStmt :=
  @MainTheorem.infeasible_path_red123_main

theorem infeasible_H0_main_rfl :
    SpecGate.infeasible_H0_mainStmt =
    (¬ HasZeroRootPersistentTree 4 4 (matrixOfSupports H0Supports)) := rfl

theorem infeasible_H0_main : SpecGate.infeasible_H0_mainStmt :=
  @MainTheorem.infeasible_H0_main

theorem activeCalls_exact_main_rfl :
    SpecGate.activeCalls_exact_mainStmt =
    (∀ (k : ℕ),
    activeCalls k = 3 * 2 ^ k - 2) := rfl

theorem activeCalls_exact_main : SpecGate.activeCalls_exact_mainStmt :=
  @MainTheorem.activeCalls_exact_main

theorem Kk_feasible_all_k_main_rfl :
    SpecGate.Kk_feasible_all_k_mainStmt =
    (∀ (k : ℕ),
    HasZeroRootPersistentTree (5 + 4 * k) (5 + 3 * k) (matrixOfSupports (KkSupports k))) := rfl

theorem Kk_feasible_all_k_main : SpecGate.Kk_feasible_all_k_mainStmt :=
  @MainTheorem.Kk_feasible_all_k_main

theorem Jk_red123_infeasible_all_k_main_rfl :
    SpecGate.Jk_red123_infeasible_all_k_mainStmt =
    (∀ (k : ℕ),
    let F := (Finset.univ.filter (fun c : Fin (5 + 3 * k) => c.val < 3 + 3 * k)).image (KkSupports k)
    let D : Finset (Fin (5 + 4 * k)) := Finset.univ.filter (fun r => r.val < 3)
    ¬ Phi F {D}) := rfl

theorem Jk_red123_infeasible_all_k_main : SpecGate.Jk_red123_infeasible_all_k_mainStmt :=
  @MainTheorem.Jk_red123_infeasible_all_k_main

theorem exists_2cnf_majority_main_rfl :
    SpecGate.exists_2cnf_majority_mainStmt =
    (∀ {p q : ℕ} (φ : List (Clause2 (p + q))) {x₁ x₂ x₃ : Fin p → Bool} (_h1 : Exists2CNFRel p q φ x₁) (_h2 : Exists2CNFRel p q φ x₂) (_h3 : Exists2CNFRel p q φ x₃),
    Exists2CNFRel p q φ (maj3 x₁ x₂ x₃)) := rfl

theorem exists_2cnf_majority_main : SpecGate.exists_2cnf_majority_mainStmt :=
  @MainTheorem.exists_2cnf_majority_main

theorem three_arms_not_2cnf_main_rfl :
    SpecGate.three_arms_not_2cnf_mainStmt =
    (ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => true | 2 => false) ∧
    ThreeArmsLossProj (fun i => match i with | 0 => false | 1 => true | 2 => true) ∧
    ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => false | 2 => true) ∧
    ¬ ThreeArmsLossProj (fun _ => true) ∧
    ∀ (q : ℕ) (φ : List (Clause2 (3 + q))),
      ¬ (∀ v : Fin 3 → Bool, Exists2CNFRel 3 q φ v ↔ ThreeArmsLossProj v)) := rfl

theorem three_arms_not_2cnf_main : SpecGate.three_arms_not_2cnf_mainStmt :=
  @MainTheorem.three_arms_not_2cnf_main

theorem four_arms_helly_main_rfl :
    SpecGate.four_arms_helly_mainStmt =
    (¬ HasZeroRootPersistentTree 5 4 (matrixOfSupports fourArmsSupports) ∧
    ∀ drop : Fin 4,
      Phi ((Finset.univ.erase drop).image fourArmsSupports) ∅) := rfl

theorem four_arms_helly_main : SpecGate.four_arms_helly_mainStmt :=
  @MainTheorem.four_arms_helly_main

theorem nonvacuity_recognize_yes_and_no_rfl :
    SpecGate.nonvacuity_recognize_yes_and_noStmt =
    ((recognize 4 3 (fun _ => false) (matrixOfSupports tiny4x3Supports)).isSome = true ∧
    (recognize 4 3 (fun i => decide (i = 0)) (matrixOfSupports tiny4x3Supports)).isSome = true ∧
    (recognize 4 4 (fun _ => false) (matrixOfSupports H0Supports)).isSome = false) := rfl

theorem nonvacuity_recognize_yes_and_no : SpecGate.nonvacuity_recognize_yes_and_noStmt :=
  @MainTheorem.nonvacuity_recognize_yes_and_no

end

section

theorem lemma5_i_components_rfl :
    SpecGate.lemma5_i_componentsStmt =
    (∀ {n : ℕ} (P R : Finset (Finset (Fin n))),
    Phi P R ↔ ∀ W ∈ activeComponents (P ∪ R), Phi (restrictEdges P W) (restrictEdges R W)) := rfl

theorem lemma5_i_components : SpecGate.lemma5_i_componentsStmt :=
  @PersistentPhylogeny.lemma5_i_components

theorem lemma5_ii_red_rfl :
    SpecGate.lemma5_ii_redStmt =
    (∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hWR : W ∈ R) (_hW : W ∈ activeComponents (P ∪ R)),
    Phi P R ↔ Phi P (R.erase W)) := rfl

theorem lemma5_ii_red : SpecGate.lemma5_ii_redStmt :=
  @PersistentPhylogeny.lemma5_ii_red

theorem lemma5_ii_black_rfl :
    SpecGate.lemma5_ii_blackStmt =
    (∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hWP : W ∈ P) (_hW : W ∈ activeComponents (P ∪ R)),
    Phi P R ↔ Phi (P.erase W) R) := rfl

theorem lemma5_ii_black : SpecGate.lemma5_ii_blackStmt :=
  @PersistentPhylogeny.lemma5_ii_black

theorem lemma5_iii_full_gain_rfl :
    SpecGate.lemma5_iii_full_gainStmt =
    (∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hW : W ∈ activeComponents (P ∪ R)) (_hnoRed : W ∉ restrictEdges R W) {B : Finset (Fin n) → Finset (Fin n)} (_hcomp : IsCompletion (restrictEdges P W) (restrictEdges R W) B) (_hBin : ∀ S ∈ restrictEdges P W, B S ⊆ W),
    ∃ S ∈ restrictEdges P W, S ∪ B S = W ∧ B S = W \ S) := rfl

theorem lemma5_iii_full_gain : SpecGate.lemma5_iii_full_gainStmt :=
  @PersistentPhylogeny.lemma5_iii_full_gain

theorem lemma5_iv_local_rfl :
    SpecGate.lemma5_iv_localStmt =
    (∀ {n : ℕ} {P_W R_W : Finset (Finset (Fin n))} {W S : Finset (Fin n)} (_hP : ∀ T ∈ P_W, T ⊆ W) (_hR : ∀ D ∈ R_W, D ⊆ W) (_hS : S ∈ P_W),
    (∃ B, IsCompletion P_W R_W B ∧ S ∪ B S = W) ↔
    Phi (P_W.erase S) (if (W \ S).Nonempty then insert (W \ S) R_W else R_W)) := rfl

theorem lemma5_iv_local : SpecGate.lemma5_iv_localStmt :=
  @PersistentPhylogeny.lemma5_iv_local

theorem lemma5_iv_global_rfl :
    SpecGate.lemma5_iv_globalStmt =
    (∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W S : Finset (Fin n)} (_hW : W ∈ activeComponents (P ∪ R)) (_hSP : S ∈ P) (_hSne : S.Nonempty) (_hSW : S ⊆ W),
    Phi (P.erase S) (if (W \ S).Nonempty then insert (W \ S) R else R) ↔
      (∀ W' ∈ activeComponents (P ∪ R), W' ≠ W →
        Phi (restrictEdges P W') (restrictEdges R W')) ∧
      (∃ B, IsCompletion (restrictEdges P W) (restrictEdges R W) B ∧ S ∪ B S = W)) := rfl

theorem lemma5_iv_global : SpecGate.lemma5_iv_globalStmt :=
  @PersistentPhylogeny.lemma5_iv_global

end

section
open Hereditary

theorem forcing_rfl :
    SpecGate.forcingStmt =
    (∀ {ι : Type} {n : ℕ} {F : Finset ι} {S B : ι → Rows n} {Q : Family n} {L : Rule ι n} {i : ι} {D : Rows n} (_w : Witness F S Q L B) (_hD : D ∈ events F S B Q) (_hi : i ∈ F) (_hx : Crosses D (S i)),
    S i ∪ B i = D ∪ S i ∧ B i = D \ S i) := rfl

theorem forcing : SpecGate.forcingStmt :=
  @Hereditary.forcing

theorem interior_le_rfl :
    SpecGate.interior_leStmt =
    (∀ {n : ℕ} {H : Family n} {M : Rows n} (_hl : Laminar H) (_hs : ∀ x : Fin n, ({x} : Rows n) ∈ H) (_hm : 1 < M.card) (E : Rows n),
    interior H M E ⊆ E) := rfl

theorem interior_le : SpecGate.interior_leStmt :=
  @Hereditary.interior_le

theorem projected_pair_rfl :
    SpecGate.projected_pairStmt =
    (∀ {n : ℕ} {H : Family n} {M A : Rows n} (_hl : Laminar H) (_hs : ∀ x : Fin n, ({x} : Rows n) ∈ H) (_hm : 1 < M.card) (_ha : A ⊆ M) (_hmin : ∀ X ∈ H, A ⊆ X → M ⊆ X) (_hnc : ∀ X ∈ H, ¬ Crosses X A) (b : Rows n) (_hd : Disjoint b A),
    interior H M (A ∪ b) ⊆ A ∪ b ∧ interior H M b ⊆ b ∧
      interior H M (A ∪ b) \ interior H M b = A) := rfl

theorem projected_pair : SpecGate.projected_pairStmt :=
  @Hereditary.projected_pair

theorem interior_union_rfl :
    SpecGate.interior_unionStmt =
    (∀ {n : ℕ} {H : Family n} {M A : Rows n} (_hl : Laminar H) (_hs : ∀ x : Fin n, ({x} : Rows n) ∈ H) (_hm : 1 < M.card) (_ha : A ⊆ M) (_hmin : ∀ X ∈ H, A ⊆ X → M ⊆ X) (_hnc : ∀ X ∈ H, ¬ Crosses X A) (E : Rows n),
    A ∪ interior H M E = interior H M (A ∪ E)) := rfl

theorem interior_union : SpecGate.interior_unionStmt :=
  @Hereditary.interior_union

theorem extension_containment_rfl :
    SpecGate.extension_containmentStmt =
    (∀ {ι : Type} {n : ℕ} {F : Finset ι} {S B : ι → Rows n} {Q H : Family n} {L : Rule ι n} (_hd : Downward F L) (_w : Witness F S ∅ L B) (_he : checkedClose F S Q L = some H),
    ∃ B', Witness F S Q L B' ∧ ∀ i ∈ F, Shrinks H (S i) (B i) (B' i)) := rfl

theorem extension_containment : SpecGate.extension_containmentStmt :=
  @Hereditary.extension_containment

theorem extension_rfl :
    SpecGate.extensionStmt =
    (∀ {ι : Type} {n : ℕ} {F : Finset ι} {L : Rule ι n} (_hd : Downward F L) (S : ι → Rows n) (Q : Family n),
    Feasible F S Q L ↔ Feasible F S ∅ L ∧ (checkedClose F S Q L).isSome) := rfl

theorem extension : SpecGate.extensionStmt :=
  @Hereditary.extension

theorem pairwise_rfl :
    SpecGate.pairwiseStmt =
    (∀ {ι : Type} {n : ℕ} {F : Finset ι} {L : Rule ι n} (_hd : Downward F L) (S : ι → Rows n) (Q : Family n),
    Feasible F S Q L ↔ ∀ R ⊆ Q, R.card ≤ 2 → Feasible F S R L) := rfl

theorem pairwise : SpecGate.pairwiseStmt :=
  @Hereditary.pairwise

theorem nonhereditary_rfl :
    SpecGate.nonhereditaryStmt =
    (¬ Downward Finset.univ badRule ∧
    Feasible Finset.univ badSupports ∅ badRule ∧
    (checkedClose Finset.univ badSupports {{0,1,2}} badRule).isSome ∧
    ¬ Feasible Finset.univ badSupports {{0,1,2}} badRule) := rfl

theorem nonhereditary : SpecGate.nonhereditaryStmt :=
  @Hereditary.nonhereditary

end

section
open Hereditary

theorem reconstruct_rfl :
    SpecGate.reconstructStmt =
    (∀ {n m : ℕ} {A : Fin m → Bool} {M : Fin n → Fin m → Bool} {L : Rule (Fin m) n} (_hd : Downward (inactive A) L) (_hf : Feasible (inactive A) (support M) (activeZeroSets A M) L),
    ∃ T : CompactTree n m A, Output M L T) := rfl

theorem reconstruct : SpecGate.reconstructStmt :=
  @Hereditary.reconstruct

theorem hereditary_pairs_rfl :
    SpecGate.hereditary_pairsStmt =
    (∀ {n m : ℕ} {A : Fin m → Bool} {L : Rule (Fin m) n} (_hd : Downward (inactive A) L) (M : Fin n → Fin m → Bool),
    TreeExists A M L ↔ Feasible (inactive A) (support M) (activeZeroSets A M) L) := rfl

theorem hereditary_pairs : SpecGate.hereditary_pairsStmt :=
  @Hereditary.hereditary_pairs

end

section
open Hereditary

theorem short_list_rfl :
    SpecGate.short_listStmt =
    (∀ {n m : ℕ} {F : Finset (Fin m)} (_hF : F.Nonempty) (S : Fin m → Rows n),
    (∃ i ∈ F, Quiet F S (S i)) ∨
    (∃ i ∈ F, ∃ W, S i ⊂ W ∧ (S i).Nonempty ∧ Quiet F S W ∧ Quiet F S (W \ S i)) ∨
    ∃ D, Offers F S D) := rfl

theorem short_list : SpecGate.short_listStmt :=
  @Hereditary.short_list

end

section
open Hereditary Decision

theorem linear_queries_rfl :
    SpecGate.linear_queriesStmt =
    (∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n),
    Solver F S Q) := rfl

theorem linear_queries : SpecGate.linear_queriesStmt :=
  @Hereditary.linear_queries

end

section
open Hereditary Decision

theorem reconstruction_queries_rfl :
    SpecGate.reconstruction_queriesStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    ∃ t : Decision (Query m n) (Option (CompactTree n m A)),
    ∀ L, Downward (inactive A) L →
      let r := run (Function.uncurry L) t
      r.1.length ≤ 4*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧ ∀ T, r.2 = some T → Output M L T) := rfl

theorem reconstruction_queries : SpecGate.reconstruction_queriesStmt :=
  @Hereditary.reconstruction_queries

end

section
open Uniform Hereditary Decision

theorem synthesis_rfl :
    SpecGate.synthesisStmt =
    (∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n),
    Meets F S Q (synthesize F S Q)) := rfl

theorem synthesis : SpecGate.synthesisStmt :=
  @Uniform.synthesis

theorem uniform_reconstruction_rfl :
    SpecGate.uniform_reconstructionStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (_hd : Downward (inactive A) L),
    let r := run (Function.uncurry L) (algorithm A M)
    r.1.length ≤ 4*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → T.numEdges ≤ 2*m ∧ ∃ h : T.Valid M, Respects (T.toGeneral h) L) := rfl

theorem uniform_reconstruction : SpecGate.uniform_reconstructionStmt :=
  @Uniform.uniform_reconstruction

end

section
open Hereditary

theorem three_row_lower_rfl :
    SpecGate.three_row_lowerStmt =
    (∀ (m : ℕ) (t : Decision (Fin (m+1) × Rows 3) Bool) (_correct : ∀ f, Downward Finset.univ (Function.curry f) → ((Decision.run f t).2 = true ↔ Feasible Finset.univ anchor ∅ (Function.curry f))),
    m ≤ (Decision.run allow3 t).1.length) := rfl

theorem three_row_lower : SpecGate.three_row_lowerStmt :=
  @Hereditary.three_row_lower

end

section
open Decision

theorem agree_rfl :
    SpecGate.agreeStmt =
    (∀ {X Y : Type} (t : Decision X Y) (f g : X → Bool) (_h : ∀ x ∈ (run f t).1, f x = g x),
    run f t = run g t) := rfl

theorem agree : SpecGate.agreeStmt :=
  @Decision.agree

theorem sensitive_rfl :
    SpecGate.sensitiveStmt =
    (∀ {X Y : Type} {I : Type} [Fintype I] (t : Decision X Y) (f : X → Bool) (q : I → X) (_hq : Function.Injective q) (g : I → X → Bool) (_same : ∀ i x, x ≠ q i → f x = g i x) (_opposite : ∀ i, (run f t).2 ≠ (run (g i) t).2),
    Fintype.card I ≤ (run f t).1.length) := rfl

theorem sensitive : SpecGate.sensitiveStmt :=
  @Decision.sensitive

end

section
open Hereditary

theorem connected_union_rfl :
    SpecGate.connected_unionStmt =
    (∀ {n : ℕ} {H : Family n} {A C : Rows n} (_hl : Laminar H) (_he : ∅ ∈ H) (_ha : Difference H A) (_hc : Difference H C) (_hm : (A ∩ C).Nonempty),
    Difference H (A ∪ C)) := rfl

theorem connected_union : SpecGate.connected_unionStmt :=
  @Hereditary.connected_union

end

section
open Ordinary Hereditary

theorem Trace.preserve_rfl :
    SpecGate.Trace.preserveStmt =
    (∀ {n : ℕ} {P R K q P' R' : Family n} {W : Rows n} {B : Rows n → Rows n} (_ht : Trace q P R P' R') (_h : Follows W K q B P R) (_hl : Laminar K),
    Phi P' R') := rfl

theorem Trace.preserve : SpecGate.Trace.preserveStmt :=
  @Ordinary.Trace.preserve

end

section
open Ordinary Hereditary

theorem safety_rfl :
    SpecGate.safetyStmt =
    (∀ {n : ℕ} {P R : Family n} {W : Rows n} (_hw : W ∈ activeComponents (P ∪ R)) (_hp : W ∉ restrictEdges P W) (_hr : W ∉ restrictEdges R W) (_h : Phi (restrictEdges P W) (restrictEdges R W)),
    ∃ x, Safe (restrictEdges P W) W x ∧
      AllOrders (ordinarySignature (restrictEdges P W) x) (restrictEdges P W) (restrictEdges R W)) := rfl

theorem safety : SpecGate.safetyStmt :=
  @Ordinary.safety

theorem retry_iff_rfl :
    SpecGate.retry_iffStmt =
    (∀ {n : ℕ} (k : ℕ) (P R : Family n) (_hk : 2 * P.card + R.card < k),
    retry k P R ↔ Phi P R) := rfl

theorem retry_iff : SpecGate.retry_iffStmt :=
  @Ordinary.retry_iff

theorem full_retries_rfl :
    SpecGate.full_retriesStmt =
    (∀ {n : ℕ} (P R : Family n),
    retry (2 * P.card + R.card + 1) P R ↔ HasRedBlackReduction P R) := rfl

theorem full_retries : SpecGate.full_retriesStmt :=
  @Ordinary.full_retries

end

section
open Search

theorem branching_rfl :
    SpecGate.branchingStmt =
    (candidates tiny true = [[7]] ∧ play tiny 7 = plain [10,12] [8] ∧
    candidates (play tiny 7) true = [[10],[12]] ∧
    play (play tiny 7) 10 = plain [] ∧ play (play tiny 7) 12 = plain [] ∧
    play hiddenFour 7 = play tiny 7 ∧ candidates hiddenFour true = [[7],[14]] ∧
    candidates (play (plain [3,13,23]) 23) true = [[3],[13]] ∧
    candidates (play (plain [15,6,12]) 15) true = [[6],[12]] ∧
    play (plain [3,6]) 3 = plain []) := rfl

theorem branching : SpecGate.branchingStmt :=
  @Search.branching

theorem nondegenerate_rfl :
    SpecGate.nondegenerateStmt =
    (candidates hiddenFive true = [[29]] ∧
    candidates (play hiddenFive 29) true = [[3],[12]] ∧
    degenerate hiddenFive = false ∧ degenerate (play hiddenFive 29) = false ∧
    candidates large true = [[59]] ∧ play large 59 = plain [7,14,28] [4] ∧
    degenerate large = false ∧ degenerate (play large 59) = false ∧
    candidates (play large 59) true = [[7],[28]] ∧
    parts (batch large [59,7]) = [plain [14,28] [24,4]] ∧
    parts (batch large [59,28]) = [plain [7,14] [3,4]] ∧
    batch large [59,7,14] = plain [] ∧ batch large [59,28,14] = plain []) := rfl

theorem nondegenerate : SpecGate.nondegenerateStmt :=
  @Search.nondegenerate

theorem split_example_rfl :
    SpecGate.split_exampleStmt =
    (candidates splitGraph true = [[15],[126]] ∧
    parts (play splitGraph 15) = [plain [6,12],plain [48,96]] ∧
    candidates (plain [6,12]) true = [[6],[12]] ∧
    candidates (plain [48,96]) true = [[48],[96]]) := rfl

theorem split_example : SpecGate.split_exampleStmt :=
  @Search.split_example

theorem empty_active_rfl :
    SpecGate.empty_activeStmt =
    (candidates star true = [[3],[5],[9]] ∧
    (candidates star true).all (fun q => (candidates (batch star q) true).isEmpty) = true ∧
    candidates (play star 3) false = [[5],[9]] ∧
    safe (skeleton (play star 3) true) 1 = true ∧
    batch (skeleton (play star 3) true) [5,9] = plain [] ∧
    batch (skeleton (play star 3) true) [9,5] = plain []) := rfl

theorem empty_active : SpecGate.empty_activeStmt :=
  @Search.empty_active

theorem shortcut_rfl :
    SpecGate.shortcutStmt =
    (maximal batchFive.black = [24,15] ∧ maximal batchSix.black = [56,47,31] ∧
    degenerate batchFive = true ∧ degenerate batchSix = true ∧
    (∀ q ∈ (maximal batchFive.black).permutations', batch batchFive q = stuck) ∧
    (∀ q ∈ (maximal batchSix.black).permutations', batch batchSix q = stuck) ∧
    reducible 3 stuck = false) := rfl

theorem shortcut : SpecGate.shortcutStmt :=
  @Search.shortcut

theorem transition_table_rfl :
    SpecGate.transition_tableStmt =
    (∀ (red : Bool),
    trials (seed red) = [] ∧
    trials (layer red) = [[exposed red, companion], [middle red]] ∧
    trials (middle red) = [[exposed red]]) := rfl

theorem transition_table : SpecGate.transition_tableStmt :=
  @Search.transition_table

theorem visits_rfl :
    SpecGate.visitsStmt =
    (∀ (red : Bool) (k fuel : ℕ) (_hf : 2*k < fuel),
    visit fuel (nest red k) = (false,3*2^k-2)) := rfl

theorem visits : SpecGate.visitsStmt :=
  @Search.visits

theorem cap_orders_rfl :
    SpecGate.cap_ordersStmt =
    (candidates cap true = [[15],[24]] ∧ degenerate cap = true ∧
    parts (batch cap [24,15]) = [exposed true] ∧
    parts (batch cap [15,24]) = [exposed true] ∧
    parts (batch cap [24]) = [exposed true]) := rfl

theorem cap_orders : SpecGate.cap_ordersStmt :=
  @Search.cap_orders

theorem positive_first_trial_rfl :
    SpecGate.positive_first_trialStmt =
    (∀ (k : ℕ),
    HasZeroRootPersistentTree (5 + 4*k) (5 + 3*k)
      (Counterexamples.matrixOfSupports (Counterexamples.KkSupports k)) ∧
    ∀ q ∈ ([[24],[24,15],[15,24]] : List (List ℕ)),
      firstTrial k q = (false,3*2^k-2) ∧ 2^k ≤ (firstTrial k q).2) := rfl

theorem positive_first_trial : SpecGate.positive_first_trialStmt :=
  @Search.positive_first_trial

end

section
open Ordinary Hereditary

theorem batches_spec_rfl :
    SpecGate.batches_specStmt =
    (∀ {n : ℕ} (q : Family n) (post : BatchTest n) (P R : Family n),
    batches q post P R = true ↔
      ∀ p r, Trace q P R p r → Disjoint p q → post p r = true) := rfl

theorem batches_spec : SpecGate.batches_specStmt :=
  @Ordinary.batches_spec

theorem candidate_spec_rfl :
    SpecGate.candidate_specStmt =
    (∀ {n : ℕ} (P : Family n) (W : Rows n) (x : Fin n),
    candidate P W x = true ↔ Safe P W x) := rfl

theorem candidate_spec : SpecGate.candidate_specStmt :=
  @Ordinary.candidate_spec

theorem enumerate_spec_rfl :
    SpecGate.enumerate_specStmt =
    (∀ {n : ℕ} (k : ℕ) (P R : Family n),
    enumerate k P R = true ↔ retry k P R) := rfl

theorem enumerate_spec : SpecGate.enumerate_specStmt :=
  @Ordinary.enumerate_spec

theorem executable_retries_rfl :
    SpecGate.executable_retriesStmt =
    (∀ {n : ℕ} (P R : Family n),
    enumerate (2 * P.card + R.card + 1) P R = true ↔ HasRedBlackReduction P R) := rfl

theorem executable_retries : SpecGate.executable_retriesStmt :=
  @Ordinary.executable_retries

end

section
open Search Counterexamples

theorem layer_cells_rfl :
    SpecGate.layer_cellsStmt =
    (∀ {k : ℕ} (j : Fin k) (a : Fin 3) (r : Fin (5+4*k)),
    data k r ⟨3+3*j.val+a.val,by omega⟩ = true ↔ pattern j.val a.val r.val) := rfl

theorem layer_cells : SpecGate.layer_cellsStmt :=
  @Search.layer_cells

theorem packed_input_rfl :
    SpecGate.packed_inputStmt =
    (∀ (k : ℕ),
    readCap (data k) = cap ∧ stack (data k) = nest true k) := rfl

theorem packed_input : SpecGate.packed_inputStmt :=
  @Search.packed_input

theorem matrix_calls_rfl :
    SpecGate.matrix_callsStmt =
    (∀ (k : ℕ),
    HasZeroRootPersistentTree (5+4*k) (5+3*k) (data k) ∧
    ∀ q ∈ ([[24],[24,15],[15,24]] : List (List ℕ)),
      matrixTrial (data k) q = (false,3*2^k-2) ∧ 2^k ≤ (matrixTrial (data k) q).2) := rfl

theorem matrix_calls : SpecGate.matrix_callsStmt :=
  @Search.matrix_calls

theorem matrix_recurrence_rfl :
    SpecGate.matrix_recurrenceStmt =
    (∀ (k : ℕ),
    (matrixTrial (data (k+1)) [24]).2 = 2*(matrixTrial (data k) [24]).2 + 2) := rfl

theorem matrix_recurrence : SpecGate.matrix_recurrenceStmt :=
  @Search.matrix_recurrence

end

section
open Blocks Counterexamples Hereditary

theorem arms_ok_rfl :
    SpecGate.arms_okStmt =
    (∀ c, Valid threeArmsSupports (armsLoss c)) := rfl

theorem arms_ok : SpecGate.arms_okStmt :=
  @Blocks.arms_ok

theorem arms_count_rfl :
    SpecGate.arms_countStmt =
    (∀ c i, (armsLoss c i).card = if c = i then 2 else 1) := rfl

theorem arms_count : SpecGate.arms_countStmt :=
  @Blocks.arms_count

theorem arms_table_rfl :
    SpecGate.arms_tableStmt =
    (∀ (B : Colour → Rows 4),
    Valid threeArmsSupports B ↔ ∃ c, B = armsLoss c) := rfl

theorem arms_table : SpecGate.arms_tableStmt :=
  @Blocks.arms_table

theorem loss_projection_rfl :
    SpecGate.loss_projectionStmt =
    (∀ (x : Triple),
    Project threeArmsSupports lossBits x ↔ x ∈ lossPatterns) := rfl

theorem loss_projection : SpecGate.loss_projectionStmt :=
  @Blocks.loss_projection

theorem gain_projection_rfl :
    SpecGate.gain_projectionStmt =
    (∀ (x : Triple),
    Project gains inclusionBits x ↔ x ∈ gainPatterns) := rfl

theorem gain_projection : SpecGate.gain_projectionStmt :=
  @Blocks.gain_projection

theorem negative_projection_rfl :
    SpecGate.negative_projectionStmt =
    (∀ (x : Triple),
    Project negative negativeBits x ↔ x ≠ (true,true,true)) := rfl

theorem negative_projection : SpecGate.negative_projectionStmt :=
  @Blocks.negative_projection

theorem obstructions_rfl :
    SpecGate.obstructionsStmt =
    (Obstruct (Project threeArmsSupports lossBits) ∧
    Obstruct (Project gains inclusionBits) ∧ Obstruct (Project negative negativeBits)) := rfl

theorem obstructions : SpecGate.obstructionsStmt :=
  @Blocks.obstructions

end

section
open UnitBudget Counterexamples Hereditary Blocks

theorem zero_rfl :
    SpecGate.zeroStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    Shared S g 0 ↔ Feasible Finset.univ S ∅ (cap n g 0)) := rfl

theorem zero : SpecGate.zeroStmt :=
  @UnitBudget.zero

theorem request_iff_rfl :
    SpecGate.request_iffStmt =
    (∀ {n m : ℕ} {L : Rule (Fin m) n} (_hd : Downward Finset.univ L) (S : Fin m → Rows n) (z : Fin m → Bool),
    Feasible Finset.univ S (requests S z) L ↔
      ∃ B, Witness Finset.univ S ∅ L B ∧ ∀ i, z i = true → B i = ∅) := rfl

theorem request_iff : SpecGate.request_iffStmt :=
  @UnitBudget.request_iff

theorem quadratic_rfl :
    SpecGate.quadraticStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    (pairGrid m).length = m*m ∧ (formula S g).length ≤ 2*m*m) := rfl

theorem quadratic : SpecGate.quadraticStmt :=
  @UnitBudget.quadratic

theorem unit_rfl :
    SpecGate.unitStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    Shared S g 1 ↔ Feasible Finset.univ S ∅ (cap n g 1) ∧ SAT (formula S g)) := rfl

theorem unit : SpecGate.unitStmt :=
  @UnitBudget.unit

end

section
open UnitBudget Hereditary

theorem cap_down_rfl :
    SpecGate.cap_downStmt =
    (∀ {m : ℕ} (n : ℕ) (g : Graph m) (b : ℕ),
    Downward Finset.univ (cap n g b)) := rfl

theorem cap_down : SpecGate.cap_downStmt :=
  @UnitBudget.cap_down

end

section
open Greedy Hereditary

theorem some_trial_rfl :
    SpecGate.some_trialStmt =
    (∀ {n m : ℕ} {F : Finset (Fin m)} {S : Fin m → Rows n} {L : Rule (Fin m) n} (_hd : Downward F L) (_hf : F.Nonempty) (_h : Feasible F S ∅ L),
    ∃ i ∈ F, test F S L i = true) := rfl

theorem some_trial : SpecGate.some_trialStmt :=
  @Greedy.some_trial

theorem retire_rfl :
    SpecGate.retireStmt =
    (∀ {n m : ℕ} {F : Finset (Fin m)} {S : Fin m → Rows n} {L : Rule (Fin m) n} {i : Fin m} (_hd : Downward F L) (_hi : i ∈ F) (_ht : test F S L i = true),
    Feasible F S ∅ L ↔ Feasible (F.erase i) S ∅ L) := rfl

theorem retire : SpecGate.retireStmt :=
  @Greedy.retire

theorem loop_spec_rfl :
    SpecGate.loop_specStmt =
    (∀ {n m : ℕ} {F : Finset (Fin m)} {L : Rule (Fin m) n} (k : ℕ) (_hd : Downward F L) (_hk : F.card < k) (S : Fin m → Rows n),
    ((loop k S L F).1 = true ↔ Feasible F S ∅ L) ∧ (loop k S L F).2 ≤ F.card * m) := rfl

theorem loop_spec : SpecGate.loop_specStmt :=
  @Greedy.loop_spec

theorem recognize_caps_rfl :
    SpecGate.recognize_capsStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (L : Rule (Fin m) n) (_hd : Downward Finset.univ L),
    ((loop (m+1) S L Finset.univ).1 = true ↔ Feasible Finset.univ S ∅ L) ∧
      (loop (m+1) S L Finset.univ).2 ≤ m*m) := rfl

theorem recognize_caps : SpecGate.recognize_capsStmt :=
  @Greedy.recognize_caps

end

section
open Sweeps Hereditary

theorem sweeps_spec_rfl :
    SpecGate.sweeps_specStmt =
    (∀ {n m : ℕ} (F H : Family n) (k : ℕ) (_hf : F.card ≤ m) (_hl : Laminar H) (_hn : ∀ d ∈ H, d.Nonempty),
    (sweeps F k H).1 = closeLoop F k H ∧ (sweeps F k H).2 ≤ k * roundCost n m) := rfl

theorem sweeps_spec : SpecGate.sweeps_specStmt :=
  @Sweeps.sweeps_spec

theorem check_spec_rfl :
    SpecGate.check_specStmt =
    (∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) (L : Rule (Fin m) n) (_hq : Q.card ≤ 2),
    (check F S Q L).1 = (checkedClose F S Q L).isSome ∧
      (check F S Q L).2 ≤ checkCost n m) := rfl

theorem check_spec : SpecGate.check_specStmt :=
  @Sweeps.check_spec

end

section
open BudgetWork Hereditary UnitBudget

theorem retire_spec_rfl :
    SpecGate.retire_specStmt =
    (∀ {n m : ℕ} (k : ℕ) (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n),
    (retireLoop k S L F).1 = (Greedy.loop k S L F).1 ∧
    (retireLoop k S L F).2 ≤ k * (m * pickCost n m)) := rfl

theorem retire_spec : SpecGate.retire_specStmt :=
  @BudgetWork.retire_spec

theorem pairs_spec_rfl :
    SpecGate.pairs_specStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    (compilePairs S g).1 = formula S g ∧ (compilePairs S g).2 ≤ pairCost n m) := rfl

theorem pairs_spec : SpecGate.pairs_specStmt :=
  @BudgetWork.pairs_spec

theorem polynomial_scans_rfl :
    SpecGate.polynomial_scansStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (_hb : b ≤ 1),
    ((runSmall S g b).1 = true ↔ Shared S g b) ∧
    (runSmall S g b).2 ≤ totalCost n m) := rfl

theorem polynomial_scans : SpecGate.polynomial_scansStmt :=
  @BudgetWork.polynomial_scans

end

section
open Elimination Counterexamples UnitBudget

theorem buffer_spec_rfl :
    SpecGate.buffer_specStmt =
    (∀ {m : ℕ} (t : Table m) (layer : Address m → Gate m),
    (cells t layer).card = (m*2)*(m*2) ∧ buffer t layer = materialize t layer) := rfl

theorem buffer_spec : SpecGate.buffer_specStmt :=
  @Elimination.buffer_spec

theorem buffered_eq_rfl :
    SpecGate.buffered_eqStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    buffered φ = solve φ) := rfl

theorem buffered_eq : SpecGate.buffered_eqStmt :=
  @Elimination.buffered_eq

theorem buffered_spec_rfl :
    SpecGate.buffered_specStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    ((buffered φ).1 = true ↔ SAT φ) ∧
    (buffered φ).2 =
      (m*2)*(m*2)*(6*φ.length+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1)) := rfl

theorem buffered_spec : SpecGate.buffered_specStmt :=
  @Elimination.buffered_spec

end

section
open SmallBudget Hereditary UnitBudget Elimination

theorem small_correct_rfl :
    SpecGate.small_correctStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (_hb : b ≤ 1),
    let r := decideSmall S g b
    (r.1 = true ↔ Shared S g b) ∧
    r.2.1 ≤ 2*m*m ∧
    r.2.2 ≤ (m*2)*(m*2)*(6*(2*m*m)+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1)) := rfl

theorem small_correct : SpecGate.small_correctStmt :=
  @SmallBudget.small_correct

end

section
open Minimize Hereditary

theorem sweep_spec_rfl :
    SpecGate.sweep_specStmt =
    (∀ {n : ℕ} (f : Mask n → Bool × ℕ) (k : ℕ) (_hm : ∀ C B, Below C B → (f C).1 = true → (f B).1 = true) (_hc : ∀ C, (f C).2 ≤ k) (xs : List (Cell n)) (B : Mask n) (_hb : (f B).1 = true),
    let z := sweep f xs B
    Below z.1 B ∧ (f z.1).1 = true ∧ z.2 ≤ xs.length*k ∧
    ∀ C, Below C z.1 → (f C).1 = true → ∀ p ∈ xs, p.2 ∈ z.1 p.1 → p.2 ∈ C p.1) := rfl

theorem sweep_spec : SpecGate.sweep_specStmt :=
  @Minimize.sweep_spec

theorem trial_spec_rfl :
    SpecGate.trial_specStmt =
    (∀ {n m : ℕ} {A : Fin m → Bool} {L : Rule (Fin m) n} (_hd : Downward (inactive A) L) (M : Fin n → Fin m → Bool) (B : Mask n),
    ((trial A M L B).1 = true ↔
      Feasible (inactive A) (support M) (activeZeroSets A M) (limited M L B)) ∧
    (trial A M L B).2 ≤ m*m+1) := rfl

theorem trial_spec : SpecGate.trial_specStmt :=
  @Minimize.trial_spec

theorem build_spec_rfl :
    SpecGate.build_specStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (_hd : Downward (inactive A) L),
    ((build A M L).1.isSome ↔ TreeExists A M L) ∧
    (∀ T, (build A M L).1 = some T → Output M L T) ∧
    (build A M L).2 ≤ (m*n+1)*(m*m+1)) := rfl

theorem build_spec : SpecGate.build_specStmt :=
  @Minimize.build_spec

end

section
open Elimination Counterexamples UnitBudget

theorem compile_correct_rfl :
    SpecGate.compile_correctStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    Possible (initial φ).1 ↔ SAT φ) := rfl

theorem compile_correct : SpecGate.compile_correctStmt :=
  @Elimination.compile_correct

theorem eliminate_iff_rfl :
    SpecGate.eliminate_iffStmt =
    (∀ {m : ℕ} (t : Table m) (i : Fin m),
    Possible (materialize t (eliminate i)).1 ↔ Possible t) := rfl

theorem eliminate_iff : SpecGate.eliminate_iffStmt :=
  @Elimination.eliminate_iff

theorem solve_correct_rfl :
    SpecGate.solve_correctStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    (solve φ).1 = true ↔ SAT φ) := rfl

theorem solve_correct : SpecGate.solve_correctStmt :=
  @Elimination.solve_correct

theorem gate_count_rfl :
    SpecGate.gate_countStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    (solve φ).2 =
      (m*2)*(m*2)*(6*φ.length+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1)) := rfl

theorem gate_count : SpecGate.gate_countStmt :=
  @Elimination.gate_count

theorem budget_one_rfl :
    SpecGate.budget_oneStmt =
    (∀ {m : ℕ} {n : ℕ} (S : Fin m → Hereditary.Rows n) (g : Graph m),
    Shared S g 1 ↔ Hereditary.Feasible Finset.univ S ∅ (cap n g 1) ∧
      (solve (formula S g)).1 = true) := rfl

theorem budget_one : SpecGate.budget_oneStmt :=
  @Elimination.budget_one

end

section
open Matching Blocks Counterexamples

theorem perfect_rfl :
    SpecGate.perfectStmt =
    (∀ {e : ℕ} (c : Column e),
    mate (mate c) = c ∧ mate c ≠ c) := rfl

theorem perfect : SpecGate.perfectStmt :=
  @Matching.perfect

theorem forward_rfl :
    SpecGate.forwardStmt =
    (∀ {v e d : ℕ} (G : Ends v e) (_hd : 1 ≤ d) (_h : Colourable G),
    Budget G d) := rfl

theorem forward : SpecGate.forwardStmt :=
  @Matching.forward

theorem reverse_rfl :
    SpecGate.reverseStmt =
    (∀ {v e d : ℕ} (G : Ends v e) (_h : Budget G d),
    Colourable G) := rfl

theorem reverse : SpecGate.reverseStmt :=
  @Matching.reverse

theorem cell_spec_rfl :
    SpecGate.cell_specStmt =
    (∀ {v e d : ℕ} (G : Ends v e) (r : Row v e d) (c : Column e),
    ((writeCell G r c).1 = true ↔ r ∈ supports G d c) ∧ (writeCell G r c).2 ≤ 2) := rfl

theorem cell_spec : SpecGate.cell_specStmt :=
  @Matching.cell_spec

theorem reduction_rfl :
    SpecGate.reductionStmt =
    (∀ {v e : ℕ} (G : Ends v e) (b : ℕ) (_hb : 2 ≤ b),
    Colourable G ↔ Budget G (b-1)) := rfl

theorem reduction : SpecGate.reductionStmt :=
  @Matching.reduction

theorem binary_supports_rfl :
    SpecGate.binary_supportsStmt =
    (∀ {v e : ℕ} (G : Ends v e) (i : Column e),
    (supports G 1 i).card = 2) := rfl

theorem binary_supports : SpecGate.binary_supportsStmt :=
  @Matching.binary_supports

theorem dense_work_rfl :
    SpecGate.dense_workStmt =
    (∀ {v e : ℕ} (G : Ends v e) (d : ℕ),
    (∑ r : Row v e d, ∑ c : Column e, ((writeCell G r c).2 + 1)) +
      Fintype.card (Column e) ≤
      (v*4 + e*3*(2*d+1)) * ((e*3*2*2)*3) + e*3*2*2) := rfl

theorem dense_work : SpecGate.dense_workStmt :=
  @Matching.dense_work

theorem multiplicity_rfl :
    SpecGate.multiplicityStmt =
    (∀ {v e : ℕ} (G : Ends v e) (_hd : DegreeFour G) (d : ℕ) (c : Column e),
    (Finset.univ.filter (fun a => supports G d a = supports G d c)).card ≤ 4) := rfl

theorem multiplicity : SpecGate.multiplicityStmt :=
  @Matching.multiplicity

theorem dimensions_rfl :
    SpecGate.dimensionsStmt =
    (∀ (v e d : ℕ),
    Fintype.card (Row v e d) = v * 4 + (e * 3) * (2 * d + 1) ∧
    Fintype.card (Column e) = e * 3 * 2 * 2) := rfl

theorem dimensions : SpecGate.dimensionsStmt :=
  @Matching.dimensions

end

section
open Joint Blocks Counterexamples

theorem distinct_rfl :
    SpecGate.distinctStmt =
    (∀ (k : ℕ),
    Function.Injective (star (k := k))) := rfl

theorem distinct : SpecGate.distinctStmt :=
  @Joint.distinct

theorem realize_rfl :
    SpecGate.realizeStmt =
    (∀ {k : ℕ} (c : Code k),
    Valid star (losses c) ∧
    (fun i => (losses c i).card) = vector c) := rfl

theorem realize : SpecGate.realizeStmt :=
  @Joint.realize

theorem antichain_rfl :
    SpecGate.antichainStmt =
    (∀ {k : ℕ} {c d : Code k} (_h : ∀ i, vector c i ≤ vector d i),
    c = d) := rfl

theorem antichain : SpecGate.antichainStmt :=
  @Joint.antichain

theorem adversary_rfl :
    SpecGate.adversaryStmt =
    (∀ (k : ℕ) (_hk : 0 < k) (t : Decision (Address k) Bool) (_hc : ∀ f, Legal f → ((Decision.run f t).2 = true ↔ Solves f)),
    ∃ f : Address k → Bool, Legal f ∧ ¬ Solves f ∧ 3^k ≤ (Decision.run f t).1.length) := rfl

theorem adversary : SpecGate.adversaryStmt :=
  @Joint.adversary

end

section
open Intervals Hereditary

theorem trim_correct_rfl :
    SpecGate.trim_correctStmt =
    (∀ {lo hi a b : ℕ} (_ha : lo ≤ a) (_hb : b ≤ hi) (es : List Mark) (p : ℕ → ℤ) (_ho : Ordered lo hi es p),
    let r := trim a b es (p a)
    Ordered a b r.rest (shift p a) ∧
    ∀ i, a ≤ i → i ≤ b →
      (sweep i es (p i)).1 =
        weight (shift p a i) r.lead + (sweep i r.rest (shift p a i)).1) := rfl

theorem trim_correct : SpecGate.trim_correctStmt :=
  @Intervals.trim_correct

theorem difference_rfl :
    SpecGate.differenceStmt =
    (∀ {α : Type} [DecidableEq α] {rank : α → ℕ} {A B : Finset α} (_ha : Interval rank A) (_hb : Interval rank B),
    TwoRuns rank (A \ B)) := rfl

theorem difference : SpecGate.differenceStmt :=
  @Intervals.difference

theorem two_runs_rfl :
    SpecGate.two_runsStmt =
    (∀ {n : ℕ} (P : Family n) (_h : Phi P ∅),
    ∃ r : Fin n → ℕ, Function.Injective r ∧ ∀ S ∈ P, TwoRuns r S) := rfl

theorem two_runs : SpecGate.two_runsStmt :=
  @Intervals.two_runs

theorem halve_spec_rfl :
    SpecGate.halve_specStmt =
    (∀ (fuel lo hi : ℕ) (es : List Mark) (g : ℕ) (_hlt : lo < hi) (_hf : hi-lo ≤ fuel) (_ho : Ordered lo hi es (fun _ => 0)) (_hs : Sparse lo hi es) (_hh : misses es g hi ≤ 1),
    First es g lo hi (halve fuel lo hi es g).1 ∧ (halve fuel lo hi es g).2 ≤ 27 * (hi-lo)) := rfl

theorem halve_spec : SpecGate.halve_specStmt :=
  @Intervals.halve_spec

theorem prefix_result_rfl :
    SpecGate.prefix_resultStmt =
    (∀ (k : ℕ) (es : List Mark) (g : ℕ) (_ho : Ordered 0 k es (fun _ => 0)) (_hs : Sparse 0 k es),
    let r := firstPrefix k es g
    r.2 ≤ 1 + 31*k ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ k → 1 < misses es g i
    | some j => First es g 0 k j)) := rfl

theorem prefix_result : SpecGate.prefix_resultStmt :=
  @Intervals.prefix_result

theorem label_prefix_rfl :
    SpecGate.label_prefixStmt =
    (∀ {d : ℕ} (labels : List (Rows d)) (es : List Mark) (g : ℕ) (_h : Encodes labels es g),
    let uncovered := fun i => (Finset.univ \ ((labels.take i).toFinset.biUnion id)).card
    let r := firstPrefix labels.length es g
    r.2 ≤ 1 + 31 * labels.length ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ labels.length → 1 < uncovered i
    | some j => j < labels.length ∧ uncovered (j+1) ≤ 1 ∧
        ∀ i, 0 < i → i ≤ j → 1 < uncovered i)) := rfl

theorem label_prefix : SpecGate.label_prefixStmt :=
  @Intervals.label_prefix

end

section
open Certificates Blocks Hereditary UnitBudget Matching

theorem verify_spec_rfl :
    SpecGate.verify_specStmt =
    (∀ {α ι : Type} [DecidableEq α] {rs : List α} (_hr : Enum rs) (cs : List ι) (_hc : ∀ i, i ∈ cs) (S B : ι → Finset α) (g : ι → ι → Bool) (b : ℕ),
    ((verify rs cs S B g b).1 = true ↔
      Valid S B ∧ ∀ i j, g i j = true → (B i).card + (B j).card ≤ b) ∧
    (verify rs cs S B g b).2 = cs.length * (cs.length * (15 * rs.length))) := rfl

theorem verify_spec : SpecGate.verify_specStmt :=
  @Certificates.verify_spec

theorem certificate_rfl :
    SpecGate.certificateStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ),
    (Shared S g b ↔ ∃ B, (verify (List.finRange n) (List.finRange m) S B g b).1 = true) ∧
    ∀ B, (verify (List.finRange n) (List.finRange m) S B g b).2 = m * (m * (15*n))) := rfl

theorem certificate : SpecGate.certificateStmt :=
  @Certificates.certificate

theorem matching_certificate_rfl :
    SpecGate.matching_certificateStmt =
    (∀ {v e : ℕ} (G : Ends v e) (b : ℕ) (_hb : 2 ≤ b) (rows : List (Row v e (b-1))) (cols : List (Column e)) (_hr : Enum rows) (_hc : Enum cols),
    (Colourable G ↔ ∃ B, (verify rows cols (supports G (b-1)) B links b).1 = true) ∧
    ∀ B, (verify rows cols (supports G (b-1)) B links b).2 =
      cols.length * (cols.length * (15 * rows.length))) := rfl

theorem matching_certificate : SpecGate.matching_certificateStmt :=
  @Certificates.matching_certificate

end

section
open Intervals Hereditary

theorem encoding_rfl :
    SpecGate.encodingStmt =
    (∀ {d : ℕ} (ss : List (Rows d)),
    Encodes ss (pack 0 Finset.univ ss).1 (pack 0 Finset.univ ss).2) := rfl

theorem encoding : SpecGate.encodingStmt :=
  @Intervals.encoding

theorem select_correct_rfl :
    SpecGate.select_correctStmt =
    (∀ {d : ℕ} (ss : List (Rows d)),
    let uncovered := fun i => (Finset.univ \ ((ss.take i).toFinset.biUnion id)).card
    let r := selectPrefix ss
    r.2 ≤ 1 + 31 * ss.length ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ ss.length → 1 < uncovered i
    | some j => j < ss.length ∧ uncovered (j+1) ≤ 1 ∧
        ∀ i, 0 < i → i ≤ j → 1 < uncovered i)) := rfl

theorem select_correct : SpecGate.select_correctStmt :=
  @Intervals.select_correct

end

section
open Transport Hereditary Decision

theorem traffic_rfl :
    SpecGate.trafficStmt =
    (∀ {n m : ℕ} {A : Fin m → Bool} (L : Rule (Fin m) n) (t : Decision (Query m n) (Option (CompactTree n m A))),
    (transmit L t).2 = (run (Function.uncurry L) t).2 ∧
    (transmit L t).1.length = (run (Function.uncurry L) t).1.length * (n+1) +
      (output (run (Function.uncurry L) t).2).length) := rfl

theorem traffic : SpecGate.trafficStmt :=
  @Transport.traffic

theorem wire_bound_rfl :
    SpecGate.wire_boundStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (_hd : Downward (inactive A) L) (_hn : 0 < n) (_hm : 0 < m),
    let r := transmit L (Uniform.algorithm A M)
    r.1.length ≤ 13*n*m ∧ (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → Output M L T) := rfl

theorem wire_bound : SpecGate.wire_boundStmt :=
  @Transport.wire_bound

end

section
open Intervals Hereditary

theorem holes_iff_rfl :
    SpecGate.holes_iffStmt =
    (∀ {n : ℕ} (r : Fin n → ℕ) (S : Rows n),
    Interval r (hull r S \ S) ↔ TwoRuns r S) := rfl

theorem holes_iff : SpecGate.holes_iffStmt :=
  @Intervals.holes_iff

theorem inspect_spec_rfl :
    SpecGate.inspect_specStmt =
    (∀ {n : ℕ} (r : Fin n → ℕ) (f : Fin n → Bool) (S : Rows n) (_hf : ∀ x, f x = true ↔ x ∈ S),
    ((inspect r f).1 = true ↔ TwoRuns r S) ∧ (inspect r f).2 ≤ 7*n) := rfl

theorem inspect_spec : SpecGate.inspect_specStmt :=
  @Intervals.inspect_spec

theorem order_check_rfl :
    SpecGate.order_checkStmt =
    (∀ {n m : ℕ} (r : Fin n → ℕ) (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    let v := scanOrder r A M (List.finRange m)
    (v.1 = true ↔ ∀ i ∈ inactive A, TwoRuns r (support M i)) ∧ v.2 ≤ 7*n*m) := rfl

theorem order_check : SpecGate.order_checkStmt :=
  @Intervals.order_check

end

section
open Search

theorem decode_layers_rfl :
    SpecGate.decode_layersStmt =
    (∀ {k : ℕ} (j : Fin k) (a : Fin 3),
    (∀ r : Fin (4+4*k), decode (cycleLayer (cycleData k) j a) j.val r.val =
      cycleData k r ⟨4+3*j.val+a.val,by omega⟩) ∧
    (∀ r : Fin (5+4*k), decode (project (data k) j a) j.val r.val =
      data k r ⟨3+3*j.val+a.val,by omega⟩)) := rfl

theorem decode_layers : SpecGate.decode_layersStmt :=
  @Search.decode_layers

theorem cycle_impossible_rfl :
    SpecGate.cycle_impossibleStmt =
    (∀ (k : ℕ),
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (cycleData k)) := rfl

theorem cycle_impossible : SpecGate.cycle_impossibleStmt :=
  @Search.cycle_impossible

theorem cycle_calls_rfl :
    SpecGate.cycle_callsStmt =
    (∀ (k : ℕ),
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (cycleData k) ∧
    cycleSearch (cycleData k) = (false,3*2^k-2) ∧ 2^k ≤ (cycleSearch (cycleData k)).2) := rfl

theorem cycle_calls : SpecGate.cycle_callsStmt :=
  @Search.cycle_calls

theorem cycle_recurrence_rfl :
    SpecGate.cycle_recurrenceStmt =
    (∀ (k : ℕ),
    (cycleSearch (cycleData 0)).2 = 1 ∧
    (cycleSearch (cycleData (k+1))).2 = 2*(cycleSearch (cycleData k)).2 + 2) := rfl

theorem cycle_recurrence : SpecGate.cycle_recurrenceStmt :=
  @Search.cycle_recurrence

end

section
open Encoding Matching

theorem sizes_rfl :
    SpecGate.sizesStmt =
    (∀ (v e d : ℕ),
    (rows v e d).length = v*4 + (e*3)*(2*d+1) ∧ (columns e).length = e*3*2*2) := rfl

theorem sizes : SpecGate.sizesStmt :=
  @Encoding.sizes

theorem encode_spec_rfl :
    SpecGate.encode_specStmt =
    (∀ {v e : ℕ} (G : Ends v e) (b : ℕ),
    (∀ i, readEntry i (encode G b).1 = (supports G (b-1) i,mate i)) ∧
    (encode G b).2 ≤ (e*3*2*2) * ((v*4+(e*3)*(2*(b-1)+1))*3+1)) := rfl

theorem encode_spec : SpecGate.encode_specStmt :=
  @Encoding.encode_spec

theorem encoded_reduction_rfl :
    SpecGate.encoded_reductionStmt =
    (∀ {v e : ℕ} (G : Ends v e) (b : ℕ) (_hb : 2 ≤ b),
    (Colourable G ↔ ∃ B, (checkEncoded G b B).1 = true) ∧
    (∀ i, mate (mate (e := e) i) = i ∧ mate i ≠ i) ∧
    (∀ B, (checkEncoded G b B).2 =
      (e*3*2*2) * ((e*3*2*2) * (15*(v*4+(e*3)*(2*(b-1)+1)))))) := rfl

theorem encoded_reduction : SpecGate.encoded_reductionStmt :=
  @Encoding.encoded_reduction

end

section
open Intervals Hereditary

theorem inactive_projection_rfl :
    SpecGate.inactive_projectionStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    HasZeroRootPersistentTree n m (masked A M) ↔ Phi (inactiveSupports A M) ∅) := rfl

theorem inactive_projection : SpecGate.inactive_projectionStmt :=
  @Intervals.inactive_projection

theorem one_call_rfl :
    SpecGate.one_callStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    let answer := recognize n m (fun _ => false) (masked A M)
    (answer.isSome ↔ Phi (inactiveSupports A M) ∅) ∧
    (answer = none → ∀ L, ¬ TreeExists A M L) ∧
    (answer.isSome → ∃ r : Fin n → ℕ, Function.Injective r ∧
      ∀ i ∈ inactive A, TwoRuns r (support M i))) := rfl

theorem one_call : SpecGate.one_callStmt :=
  @Intervals.one_call

end

section
open Probes Blocks Counterexamples Hereditary

theorem rectangle_rfl :
    SpecGate.rectangleStmt =
    (∀ (n m : ℕ) (t : Decision (Fin (n+4) × Fin (m+3)) Bool) (_hc : Correct t),
    n * m ≤ (Decision.run (Function.uncurry (matrixOfSupports (base n m))) t).1.length) := rfl

theorem rectangle : SpecGate.rectangleStmt :=
  @Probes.rectangle

theorem cell_lower_rfl :
    SpecGate.cell_lowerStmt =
    (∀ (n m : ℕ) (_hn : 5 ≤ n) (_hm : 4 ≤ m) (t : Decision (Fin n × Fin m) Bool) (_hc : Correct t),
    ∃ M, HasZeroRootPersistentTree n m M ∧
      (n - 4) * (m - 3) ≤ (Decision.run (Function.uncurry M) t).1.length) := rfl

theorem cell_lower : SpecGate.cell_lowerStmt :=
  @Probes.cell_lower

end

section
open Direct Hereditary

theorem direct_offers_rfl :
    SpecGate.direct_offersStmt =
    (∀ {m n : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (h : F.Nonempty),
    Good F S (choose F S h)) := rfl

theorem direct_offers : SpecGate.direct_offersStmt :=
  @Direct.direct_offers

end

section
open Hereditary

theorem plan_spec_rfl :
    SpecGate.plan_specStmt =
    (∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n),
    Test F (plan F S Q).1 S Q (plan F S Q).2) := rfl

theorem plan_spec : SpecGate.plan_specStmt :=
  @Hereditary.plan_spec

end

section
open Direct Hereditary

theorem direct_solver_rfl :
    SpecGate.direct_solverStmt =
    (∀ {m n : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) (L : Rule (Fin m) n) (_hd : Downward F L),
    LegalLog F S (exec L (program F S Q)).1 ∧
    ((exec L (program F S Q)).2 = true ↔ Feasible F S Q L) ∧
    (exec L (program F S Q)).1.length ≤ 3 * F.card) := rfl

theorem direct_solver : SpecGate.direct_solverStmt :=
  @Direct.direct_solver

end

section
open Uniform Hereditary Decision

theorem direct_reconstruction_rfl :
    SpecGate.direct_reconstructionStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool)
    (L : Rule (Fin m) n) (_hd : Downward (inactive A) L),
    let r := run (Function.uncurry L) (algorithm A M)
    r.1.length ≤ 3*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → T.numEdges ≤ 2*m ∧ ∃ h : T.Valid M, Respects (T.toGeneral h) L) := rfl

theorem direct_reconstruction : SpecGate.direct_reconstructionStmt :=
  @Uniform.direct_reconstruction

end

section
open Search

theorem flat_visit_rfl :
    SpecGate.flat_visitStmt =
    (∀ (fuel : ℕ) (g : Graph) (_hg : g.hidden = 0),
    flat true fuel [g] = visit fuel [g]) := rfl

theorem flat_visit : SpecGate.flat_visitStmt :=
  @Search.flat_visit

theorem ordinary_seed_count_rfl :
    SpecGate.ordinary_seed_countStmt =
    (∀ (k : ℕ),
    initialTrial false (k+3) (readAll (data 0)) [24] = (false,5) ∧
    initialTrial true (k+3) (readAll (data 0)) [24] = matrixTrial (data 0) [24] ∧
    (initialTrial false (k+3) (readAll (data 0)) [24]).2 ≠ 3*2^0-2) := rfl

theorem ordinary_seed_count : SpecGate.ordinary_seed_countStmt :=
  @Search.ordinary_seed_count

theorem ordinary_cycle_count_rfl :
    SpecGate.ordinary_cycle_countStmt =
    (∀ (k : ℕ),
    flat false (k+3) [readAll (cycleData 1)] = (false,5) ∧
    cycleSearch (cycleData 1) = (false,4) ∧
    (flat false (k+3) [readAll (cycleData 1)]).2 ≠ 3*2^1-2) := rfl

theorem ordinary_cycle_count : SpecGate.ordinary_cycle_countStmt :=
  @Search.ordinary_cycle_count

end

section
open BitVerifier Hereditary Blocks Certificates UnitBudget

theorem bit_certificate_rfl :
    SpecGate.bit_certificateStmt =
    (∀ {α ι : Type} [DecidableEq α] (rs : List α) (cs : List ι) (_hr : Enum rs) (_hc : Enum cs)
    (S B : Matrix α ι) (g : Adj ι) (b : ℕ),
    ((run (code b) rs cs S B g).1 = true ↔
      Valid (decode rs S) (decode rs B) ∧
        ∀ i j, g i j = true → (decode rs B i).card + (decode rs B j).card ≤ b) ∧
    (run (code b) rs cs S B g).2 =
      2+cs.length*((2+cs.length*((code b).work rs.length+4))+4)) := rfl

theorem bit_certificate : SpecGate.bit_certificateStmt :=
  @BitVerifier.bit_certificate

theorem shared_encoding_rfl :
    SpecGate.shared_encodingStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ),
    problem b (Fin n) (Fin m) (List.finRange n) (encode S) g ↔ Shared S g b) := rfl

theorem shared_encoding : SpecGate.shared_encodingStmt :=
  @BitVerifier.shared_encoding

theorem in_np_rfl :
    SpecGate.in_npStmt =
    (∀ (b : ℕ),
    InNP (problem b)) := rfl

theorem in_np : SpecGate.in_npStmt :=
  @BitVerifier.in_np

end

section
open BitReduction Matching BitVerifier

theorem writer_work_rfl :
    SpecGate.writer_workStmt =
    (∀ {v e : ℕ} (G : Ends v e) (d : ℕ),
    (writeMatrix G d).1.length = colCount e * rowCount v e d ∧
    (writeGraph G).1.length = colCount e * colCount e ∧
    (writeMatrix G d).2 + (writeGraph G).2 ≤
      (1+colCount e * rowCount v e d * 17) + (1+colCount e * colCount e * 19)) := rfl

theorem writer_work : SpecGate.writer_workStmt :=
  @BitReduction.writer_work

theorem degree_four_karp_rfl :
    SpecGate.degree_four_karpStmt =
    (∀ {v e : ℕ} (b : ℕ) (_hb : 2 ≤ b) (G : Ends v e) (_hd : DegreeFour G),
    InNP (problem b) ∧
    (Colourable G ↔ problem b (Row v e (b-1)) (Column e) (Encoding.rows v e (b-1))
      (outputMatrix G (b-1)) (outputGraph G)) ∧
    (∀ c z, outputGraph G c z = true ↔ z = mate c) ∧
    (∀ c, mate (mate (e := e) c) = c ∧ mate c ≠ c) ∧
    (∀ c, (Finset.univ.filter (fun a =>
      decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) a =
      decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) c)).card ≤ 4) ∧
    (b = 2 → ∀ c, (decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) c).card = 2) ∧
    (writeMatrix G (b-1)).2 + (writeGraph G).2 ≤
      (1+colCount e * rowCount v e (b-1) * 17) + (1+colCount e * colCount e * 19)) := rfl

theorem degree_four_karp : SpecGate.degree_four_karpStmt :=
  @BitReduction.degree_four_karp

end

section
open WordMasks Hereditary

theorem addressed_bit_rfl :
    SpecGate.addressed_bitStmt =
    (∀ {n : ℕ} (a : Rows n) (x y : Fin n) (b : Bool),
    load (write a x b).1 y = (if y = x then b else (load a y).1,1) ∧ (write a x b).2 = 1) := rfl

theorem addressed_bit : SpecGate.addressed_bitStmt :=
  @WordMasks.addressed_bit

end

section
open WordMasks Hereditary UnitBudget

theorem mask_closure_rfl :
    SpecGate.mask_closureStmt =
    (∀ {n m : ℕ} (F : Rows m) (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (a c : Rows n),
    ((check F S g b a c).1 = (checkedClose F S {a,c} (cap n g b)).isSome) ∧
    (check F S g b a c).2 ≤ checkCost n m) := rfl

theorem mask_closure : SpecGate.mask_closureStmt :=
  @WordMasks.mask_closure

end

section
open WordMasks Hereditary UnitBudget

theorem mask_greedy_rfl :
    SpecGate.mask_greedyStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ),
    ((decideCaps S g b).1 = true ↔ Feasible Finset.univ S ∅ (cap n g b)) ∧
    (decideCaps S g b).2 ≤ capsCost n m) := rfl

theorem mask_greedy : SpecGate.mask_greedyStmt :=
  @WordMasks.mask_greedy

end

section
open WordSAT UnitBudget Counterexamples

theorem table_sat_rfl :
    SpecGate.table_satStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    ((decideSAT φ).1 = true ↔ SAT φ) ∧ (decideSAT φ).2 ≤ satCost m φ.length) := rfl

theorem table_sat : SpecGate.table_satStmt :=
  @WordSAT.table_sat

end

section
open WordBudget UnitBudget Hereditary

theorem word_clauses_rfl :
    SpecGate.word_clausesStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    (clauses S g).1 = formula S g ∧ (clauses S g).2 ≤ formulaCost n m) := rfl

theorem word_clauses : SpecGate.word_clausesStmt :=
  @WordBudget.word_clauses

theorem word_small_rfl :
    SpecGate.word_smallStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (_hb : b ≤ 1),
    ((recognizeBits S g b).1 = true ↔ Shared S g b) ∧
    (recognizeBits S g b).2 ≤ polynomial n m) := rfl

theorem word_small : SpecGate.word_smallStmt :=
  @WordBudget.word_small

end


section
open SparseGraph

theorem sparse_components_rfl :
    SpecGate.sparse_componentsStmt =
    (∀ (d : ℕ) (A : List Label) (_hd : Bounded d A),
    (sparse d A).1.length ≤ d+A.length ∧
    (buildGraph d A).2 ≤ 4 + 28*d + 41*A.length ∧
    (∀ i j a, (j,a) ∈ (buildGraph d A).1 i → a ∈ A ∧ a.has i ∧ a.has j) ∧
    ∀ x y, Path (Adjacent (buildGraph d A).1) x y ↔ Path (SameLabel A) x y) := rfl

theorem sparse_components : SpecGate.sparse_componentsStmt :=
  @SparseGraph.sparse_components

end


section
open Hierarchy Hereditary

theorem hierarchy_update_rfl :
    SpecGate.hierarchy_updateStmt =
    (∀ {n : ℕ} (M : Rows n) (t : Forest n) (_hm : M.Nonempty) (_v : Valid t)
    (_hall : rows t = Finset.univ) (_hl : Laminar (nodes t)),
    (update M t).2 ≤ 8+n*5+32*weight t ∧
    ((update M t).1.isSome ↔ ∀ d ∈ nodes t, ¬ Crosses M d) ∧
    ∀ u, (update M t).1 = some u →
      Valid u ∧ rows u = Finset.univ ∧ nodes u = insert M (nodes t) ∧ Laminar (nodes u) ∧
      weight u ≤ weight t+1 ∧ (M ∈ nodes t → weight u ≤ weight t)) := rfl

theorem hierarchy_update : SpecGate.hierarchy_updateStmt :=
  @Hierarchy.hierarchy_update

end

section
open Hierarchy Hereditary

theorem hierarchy_schedule_rfl :
    SpecGate.hierarchy_scheduleStmt =
    (∀ {n : ℕ} (xs : List (Rows n)) (_hx : ∀ a ∈ xs, a.Nonempty),
    (build xs).2 ≤ 2+6*n+xs.length*(10+69*n) ∧
    ((build xs).1.isSome ↔ Laminar xs.toFinset) ∧
    ∀ u, (build xs).1 = some u → Valid u ∧ rows u = Finset.univ ∧
      nodes u = Finset.univ.image atom ∪ xs.toFinset ∧ weight u ≤ 2*n-1) := rfl

theorem hierarchy_schedule : SpecGate.hierarchy_scheduleStmt :=
  @Hierarchy.hierarchy_schedule

end

section
open EndpointBank SparseGraph Intervals

theorem endpoint_encoding_rfl :
    SpecGate.endpoint_encodingStmt =
    (∀ (d : ℕ) (ls : List Label),
    let r := prepared d ls
    Ordered 0 ls.length r.rest (fun _ => 0) ∧ Sparse 0 ls.length r.rest ∧
      r.visits ≤ d+4*ls.length ∧ ∀ i ≤ ls.length, misses r.rest r.lead i = gaps ls i 0 d) := rfl

theorem endpoint_encoding : SpecGate.endpoint_encodingStmt :=
  @EndpointBank.endpoint_encoding

theorem endpoint_prefix_rfl :
    SpecGate.endpoint_prefixStmt =
    (∀ (d : ℕ) (ls : List Label),
    let out := find d ls
    out.2 ≤ 44+40*d+1136*ls.length ∧
    (match out.1 with
     | none => ∀ i, 0 < i → i ≤ ls.length → 1 < gaps ls i 0 d
     | some j => j < ls.length ∧ gaps ls (j+1) 0 d ≤ 1 ∧
         ∀ i, 0 < i → i ≤ j → 1 < gaps ls i 0 d)) := rfl

theorem endpoint_prefix : SpecGate.endpoint_prefixStmt :=
  @EndpointBank.endpoint_prefix

end

section
open EncodedTime WordMasks BitVerifier Matching BitReduction

theorem deterministic_small_rfl :
    SpecGate.deterministic_smallStmt =
    (∀ {n m : ℕ} (b : ℕ) (_hb : b ≤ 1) (S : Matrix (Fin n) (Fin m))
    (g : Adj (Fin m)),
    (∀ i x, load (decode (List.finRange n) S i) x = (S i x,1)) ∧
    ((decideEncoded b S g).1 = true ↔ problem b (Fin n) (Fin m) (List.finRange n) S g) ∧
    (decideEncoded b S g).2 ≤ 4096*(n+m+1)^6) := rfl

theorem deterministic_small : SpecGate.deterministic_smallStmt :=
  @EncodedTime.deterministic_small

theorem encoded_colouring_rfl :
    SpecGate.encoded_colouringStmt =
    (∀ {v e : ℕ} (b : ℕ) (_hb : 2 ≤ b) (G : Ends v e)
    (_hd : DegreeFour G),
    let d := b-1
    let rs := Encoding.rows v e d
    let cs := Encoding.columns e
    InNP (problem b) ∧
    (Colourable G ↔ ∃ B, (run (code b) rs cs (outputMatrix G d) B (outputGraph G)).1 = true) ∧
    (writeMatrix G d).2+(writeGraph G).2 ≤ (4096+1224*d)*(v+e+1)^2 ∧
    ∀ B, (run (code b) rs cs (outputMatrix G d) B (outputGraph G)).2 ≤
      256*(rs.length+1)*(cs.length+1)*(cs.length+1)) := rfl

theorem encoded_colouring : SpecGate.encoded_colouringStmt :=
  @EncodedTime.encoded_colouring

end

section
open AddressLists Matching BitVerifier BitReduction

theorem counted_reduction_rfl :
    SpecGate.counted_reductionStmt =
    (∀ {v e : ℕ} (b : ℕ) (_hb : 2 ≤ b) (G : Ends v e) (_hd : DegreeFour G),
    let t := produce G (b-1)
    let rs := t.1.1
    let cs := t.1.2.1
    let S := fun i x => atBit t.1.2.2.1 (i,x)
    let g := fun i j => atBit t.1.2.2.2 (i,j)
    Certificates.Enum rs ∧ Certificates.Enum cs ∧
    InNP (problem b) ∧
    t.2 ≤ (8192+4096*(b-1))*(v+e+1)^2 ∧
    (Colourable G ↔ problem b (Row v e (b-1)) (Column e) rs S g) ∧
    (Colourable G ↔ ∃ B, (run (code b) rs cs S B g).1 = true) ∧
    ∀ B, (run (code b) rs cs S B g).2 ≤ 256*(rs.length+1)*(cs.length+1)*(cs.length+1)) := rfl

theorem counted_reduction : SpecGate.counted_reductionStmt :=
  @AddressLists.counted_reduction

end

section
open QueueScan Hereditary

theorem queue_trial_rfl :
    SpecGate.queue_trialStmt =
    (∀ {m n : ℕ} (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n)),
    Test F (trial F S Q).1 S Q.toFinset (trial F S Q).2) := rfl

theorem queue_trial : SpecGate.queue_trialStmt :=
  @QueueScan.queue_trial

theorem queue_resources_rfl :
    SpecGate.queue_resourcesStmt =
    (∀ {m n : ℕ} (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n))
    (_hn : 0 < n) (_hm : 0 < m) (_hq : Q.length ≤ m) (L : Rule (Fin m) n) (_hd : Downward F L),
    let r := execute F S Q
    let log := exec L (answer r.result).2
    r.work ≤ 920*n*m*min n m ∧ (n+3)*r.peak ≤ 16*n*m ∧
    log.1.length+(answer r.result).1.card ≤ F.card ∧ LegalLog F S log.1 ∧
    (log.2 = true ↔ (checkedClose F S Q.toFinset L).isSome)) := rfl

theorem queue_resources : SpecGate.queue_resourcesStmt :=
  @QueueScan.queue_resources

end

section
open Search

theorem flat_policy_counts_rfl :
    SpecGate.flat_policy_countsStmt =
    (∀ (k : ℕ),
    [24] ∈ candidates (readAll (data 0)) false ∧
    [24] ∈ candidates (readAll (data 0)) true ∧
    initialTrial false (k+3) (readAll (data 0)) [24] = (false,5) ∧
    initialTrial true (k+3) (readAll (data 0)) [24] = (false,1) ∧
    flat false (k+3) [readAll (cycleData 1)] = (false,5) ∧
    flat true (k+3) [readAll (cycleData 1)] = (false,4)) := rfl

theorem flat_policy_counts : SpecGate.flat_policy_countsStmt :=
  @Search.flat_policy_counts

end


section
open Discovery SparseGraph EndpointBank

theorem discovery_order_rfl :
    SpecGate.discovery_orderStmt =
    (∀ (d : ℕ) (A : List Label) (_hd : Bounded d A) (a : Label) (_ha : a ∈ A),
    let r := explore d A a
    r.work ≤ 16+66*d+79*A.length ∧ r.labels.length ≤ 1+2*(d+A.length) ∧
    Grows A (fun y => y = a.left.lo) r.labels ∧
    (∀ y, y ∈ r.seen ↔ Path (SameLabel A) a.left.lo y) ∧
    ∀ y ∈ r.seen, ∃ b ∈ r.labels, b.has y) := rfl

theorem discovery_order : SpecGate.discovery_orderStmt :=
  @Discovery.discovery_order

theorem discovery_prefix_rfl :
    SpecGate.discovery_prefixStmt =
    (∀ (d : ℕ) (A : List Label) (_hd : Bounded d A) (a : Label) (_ha : a ∈ A),
    let ls := (explore d A a).labels
    let out := select d A a
    out.2 ≤ 1198+2378*d+2351*A.length ∧
    Grows A (fun y => y = a.left.lo) ls ∧
    (∀ y, Path (SameLabel A) a.left.lo y → ∃ b ∈ ls, b.has y) ∧
    (match out.1 with
     | none => ∀ i, 0 < i → i ≤ ls.length → 1 < gaps ls i 0 d
     | some j => j < ls.length ∧ gaps ls (j+1) 0 d ≤ 1 ∧
         ∀ i, 0 < i → i ≤ j → 1 < gaps ls i 0 d)) := rfl

theorem discovery_prefix : SpecGate.discovery_prefixStmt :=
  @Discovery.discovery_prefix

end

section
open RankTable SparseGraph

theorem rank_projection_rfl :
    SpecGate.rank_projectionStmt =
    (∀ (R : Marks) (n : ℕ) (A : List Label) (_ha : Bounded n A),
    let b := project R n A
    b.2 ≤ 6+9*n+26*A.length ∧ b.1.length ≤ A.length ∧ Bounded (before R n) b.1 ∧
    (∀ j < before R n, ∃ x < n, R x = true ∧ before R x = j) ∧
    (∀ z, z ∈ b.1 ↔ ∃ a ∈ A, mapped (make R n).1 a = some z) ∧
    ∀ a ∈ A, ∀ x, R x = true →
      ((∃ z ∈ b.1, mapped (make R n).1 a = some z ∧ z.id = a.id ∧ z.has (before R x)) ↔
        a.has x)) := rfl

theorem rank_projection : SpecGate.rank_projectionStmt :=
  @RankTable.rank_projection

end

section
open ChildRanks RankTable SparseGraph

theorem child_labels_rfl :
    SpecGate.child_labelsStmt =
    (∀ {n : ℕ} (f : Owners n) (A : List Label) (_ha : Bounded n A),
    let R := (sweep f n).marked
    let b := projectChildren f A
    b.2.2 ≤ 12+25*n+26*A.length ∧ b.1.length ≤ A.length ∧
    b.2.1 = before R n ∧ b.2.1 ≤ n ∧ Bounded b.2.1 b.1 ∧
    (∀ x, R x = true ↔ x < n ∧ First f x) ∧
    ∀ i : Fin n, (∃ x < n, f x = some i) →
      ∃ x < n, f x = some i ∧ R x = true ∧
        ∀ a ∈ A, Multiple f a → (∀ j, ¬ Crosses (cell f j) (supportOf n a)) →
          ∀ y : Fin n, f y.val = some i →
            ((∃ z ∈ b.1, mapped (make R n).1 a = some z ∧ z.id = a.id ∧ z.has (before R x)) ↔
              a.has y.val)) := rfl

theorem child_labels : SpecGate.child_labelsStmt :=
  @ChildRanks.child_labels

end

section
open ChildRanks SparseGraph

theorem child_search_rfl :
    SpecGate.child_searchStmt =
    (∀ {n : ℕ} (f : Owners n) (A : List Label) (_ha : Bounded n A),
    let b := projectChildren f A
    let out := search f A
    out.2 ≤ 1217+2403*n+2377*A.length ∧
    Bounded b.2.1 b.1 ∧ Result b.2.1 out.1 b.1) := rfl

theorem child_search : SpecGate.child_searchStmt :=
  @ChildRanks.child_search

end

section
open IntervalCrossing RankTable ChildRanks SparseGraph

theorem interval_crossings_rfl :
    SpecGate.interval_crossingsStmt =
    (∀ (R : Marks) (n : ℕ) (A : List Label) (_ha : Bounded n A),
    let b := crossings R n A
    b.2 = 10+19*n+63*A.length ∧
    b.1 = (A.filter fun a => decide (Crosses (IntervalCrossing.clade n R) (supportOf n a))).map Label.id) := rfl

theorem interval_crossings : SpecGate.interval_crossingsStmt :=
  @IntervalCrossing.interval_crossings

end

section
open ForestOwners Hierarchy ChildRanks

theorem forest_owners_rfl :
    SpecGate.forest_ownersStmt =
    (∀ {n : ℕ} (t : Forest n) (_h : Valid t),
    let b := owners t
    b.2 ≤ 20*weight t+1 ∧
    (∀ x : Fin n, x ∉ rows t → b.1 x.val = none) ∧
    (∀ x ∈ rows t, ∃ i : Fin n, b.1 x.val = some i ∧ i ∈ cell b.1 i ∧ cell b.1 i ∈ tops t) ∧
    ∀ i, (cell b.1 i).Nonempty → cell b.1 i ∈ nodes t) := rfl

theorem forest_owners : SpecGate.forest_ownersStmt :=
  @ForestOwners.forest_owners

end

section
open ForestOwners Hierarchy Hereditary SparseGraph

theorem forest_search_rfl :
    SpecGate.forest_searchStmt =
    (∀ {n : ℕ} (t : Forest n) (_h : Valid t) (A : List Label) (_ha : Bounded n A),
    (query t A).2 ≤ 1220+2405*n+20*weight t+2377*A.length ∧ ExactAt t A (query t A).1) := rfl

theorem forest_search : SpecGate.forest_searchStmt :=
  @ForestOwners.forest_search

theorem install_search_rfl :
    SpecGate.install_searchStmt =
    (∀ {n : ℕ} (xs : List (Rows n)) (_hx : ∀ a ∈ xs, a.Nonempty)
    (A : List Label) (_ha : Bounded n A),
    let u := installAndSearch xs A
    u.2 ≤ 1226+2451*n+xs.length*(10+69*n)+2377*A.length ∧
    (u.1.isSome ↔ Laminar xs.toFinset) ∧
    ∀ v, u.1 = some v → ∃ t, (build xs).1 = some t ∧
      nodes t = Finset.univ.image atom ∪ xs.toFinset ∧ ExactAt t A v) := rfl

theorem install_search : SpecGate.install_searchStmt :=
  @ForestOwners.install_search

end

section
open Run Hereditary SparseGraph

theorem profile_count_rfl :
    SpecGate.profile_countStmt =
    (∀ {n m : ℕ} (M : Bank n m),
    (countRows M).1 = (profiles M).card ∧ (countRows M).2 ≤ 2+24*(n*m)) := rfl

theorem profile_count : SpecGate.profile_countStmt :=
  @Run.profile_count

end

section
open Run Hereditary SparseGraph

theorem redirect_spec_rfl :
    SpecGate.redirect_specStmt =
    (∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (d : Rows n)
    (_a : Base M s) (_b : Base M (after M s d)) (S : Rows n),
    locate (after M s d).H S = redirect (locate s.H S) S d) := rfl

theorem redirect_spec : SpecGate.redirect_specStmt :=
  @Run.redirect_spec

end

section
open Run Hereditary SparseGraph

theorem proposals_rfl :
    SpecGate.proposalsStmt =
    (∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (W : Rows n) (l : List (Rows n))
    (_b : Base M s) (_o : OpenNode M s W) (_a : Order M s W l),
    Refinements M s (propose s W l)) := rfl

theorem proposals : SpecGate.proposalsStmt :=
  @Run.proposals

end

section
open Run Hereditary SparseGraph

theorem input_labels_rfl :
    SpecGate.input_labelsStmt =
    (∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (F : Rows m) (_ht : FitsInput u M F)
    (_hp : ∀ i ∈ F, (support M i).Nonempty),
    let A := table u M F
    Bounded n A ∧ A.length ≤ m*(if u.sparse then 1 else n) ∧
    (∀ z ∈ A, (∃ i ∈ F, payload M z = support M i) ∧
      ∀ x, z.has (u.rank x) → x ∈ payload M z) ∧
    ∀ i ∈ F, ∀ x ∈ support M i, ∀ y ∈ support M i, Path (SameLabel A) (u.rank x) (u.rank y)) := rfl

theorem input_labels : SpecGate.input_labelsStmt :=
  @Run.input_labels

end

section
open Run Hereditary SparseGraph IntervalCrossing

theorem record_flags_rfl :
    SpecGate.record_flagsStmt =
    (∀ {n : ℕ} (u : Layout n) (S d : Rows n) (z : Label)
    (_hb : z.left.hi < n ∧ z.right.hi < n)
    (_he : ∀ x, z.has (u.rank x) ↔ x ∈ S),
    let p := RankTable.make (marks u d) n
    let q := RankTable.make (invert (marks u d)) n
    p.2+q.2 = 4+18*n ∧ (test p.1 q.1 n z).2 ≤ 63 ∧
    ((test p.1 q.1 n z).1 = true ↔ Crosses d S) ∧
    ((inside q.1 z).1 = false ↔ S ⊆ d)) := rfl

theorem record_flags : SpecGate.record_flagsStmt :=
  @Run.record_flags

end

section
open Run Hereditary SparseGraph IntervalCrossing

theorem complement_lookup_rfl :
    SpecGate.complement_lookupStmt =
    (∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (s : Store n m)
    (W S : Rows n) (z : Label) (_b : Base M s) (_h : Local M s W S)
    (_hp : S.Nonempty) (_hb : z.left.hi < n ∧ z.right.hi < n)
    (_he : ∀ x, z.has (u.rank x) ↔ x ∈ S),
    (successors (marks u W) n n).2 = 2+9*n ∧
    (S.card = W.card ∨ oneChild u s.H W z S.card = true ↔ S ∈ s.H ∨ W \ S ∈ s.H)) := rfl

theorem complement_lookup : SpecGate.complement_lookupStmt :=
  @Run.complement_lookup

end

section
open Run Hereditary SparseGraph

theorem forest_insert_rfl :
    SpecGate.forest_insertStmt =
    (∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (t : Hierarchy.Forest n)
    (d : Rows n) (_h : Represents s t) (_hd : d.Nonempty),
    (Hierarchy.update d t).2 ≤ 8+69*n ∧
    ((Hierarchy.update d t).1.isSome = true ↔ Fits s d) ∧
    ∀ v, (Hierarchy.update d t).1 = some v → Represents (after M s d) v) := rfl

theorem forest_insert : SpecGate.forest_insertStmt :=
  @Run.forest_insert

end

section
open Run Hereditary SparseGraph

theorem bank_capacity_rfl :
    SpecGate.bank_capacityStmt =
    (∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (ds : List (Rows n))
    (t : Store n m) (l : List (Rows n)) (q : ℕ)
    (_hn : 0 < n) (_hm : 0 < m) (_sm : Small M) (_a : Base M s)
    (_len : ds.length ≤ m) (_sat : ∀ x ∈ ds, Saturated M x)
    (_p : Checkpoint M s ds t l q),
    Base M t ∧ l.length+2*t.live.card ≤ ds.length+2*s.live.card ∧
    q+t.live.card = s.live.card ∧ footprint t l q ≤ privateWords n m) := rfl

theorem bank_capacity : SpecGate.bank_capacityStmt :=
  @Run.bank_capacity

end

section
open Run Hereditary SparseGraph

theorem live_directory_rfl :
    SpecGate.live_directoryStmt =
    (∀ {n m : ℕ} (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (s : Store n m)
    (R : Directory n m) (W d : Rows n) (_hu : u.sparse = true)
    (_fit : FitsInput u M s.live) (_b : Base M s) (_h : Accurate M s R),
    Accurate M (initial A n) (initDir A M) ∧
    localIds R W = assigned M s W ∧ batchIds u M s R W = easy M s W ∧
    Accurate M (rest M s W) (remove R (batchIds u M s R W)) ∧
    (s.live.filter (fun i => (flags u M d i).1 = true)) = crossed M s d ∧
    (Saturated M d → Fits s d → Accurate M (after M s d) (refresh u M d R))) := rfl

theorem live_directory : SpecGate.live_directoryStmt :=
  @Run.live_directory

end

section
open Run Hereditary SparseGraph

theorem interval_cut_rfl :
    SpecGate.interval_cutStmt =
    (∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (l : List Label) (_h : Exact u M l)
    (U : Rows n) (_pos : U.Nonempty) (_hc : U ⊆ cover (l.map (payload M))),
    let d := pad u U
    let result := EndpointBank.find (n+1) (d++l)
    result.2 ≤ 84+1176*n+1136*l.length ∧
    ∃ p T q, l.map (payload M) = p++T::q ∧
      result.1 = some (d.length+p.length) ∧ cut U ∅ (l.map (payload M)) = (cover p,T)) := rfl

theorem interval_cut : SpecGate.interval_cutStmt :=
  @Run.interval_cut

end

section
open Run Hereditary SparseGraph

theorem sparse_preparation_rfl :
    SpecGate.sparse_preparationStmt =
    (∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (s : Store n m) (W : Rows n)
    (_hn : 0 < n) (_hm : 0 < m) (_hu : u.sparse = true)
    (_fit : FitsInput u M s.live) (_b : Base M s) (_o : OpenNode M s W),
    (sparseChoices u M s W).1 = prepare u M s W ∧
    (sparseChoices u M s W).2 ≤ 12288*(n+m)) := rfl

theorem sparse_preparation : SpecGate.sparse_preparationStmt :=
  @Run.sparse_preparation

end

section
open Run Hereditary SparseGraph

theorem dense_cut_rfl :
    SpecGate.dense_cutStmt =
    (∀ {n m : ℕ} (M : Bank n m) (U : Rows n) (l : List Label) (_pos : U.Nonempty),
    let a := fetchCut M U l Finset.univ ∅
    a.1 = cut U ∅ (l.map (payload M)) ∧
      a.2 ≤ 2+16*l.length+16*(n*m)) := rfl

theorem dense_cut : SpecGate.dense_cutStmt :=
  @Run.dense_cut

end

section
open Run Hereditary SparseGraph

theorem dense_preparation_rfl :
    SpecGate.dense_preparationStmt =
    (∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (F : Rows m) (U V : Rows n)
    (_hn : 0 < n) (_hm : 0 < m) (_hu : u.sparse = false)
    (_hp : ∀ i ∈ F, (support M i).Nonempty),
    let r := searchLabels n (table u M F)
    r.1.map (payload M) = sequence u M F ∧
    r.2+(fetchCut M U r.1 Finset.univ ∅).2+(fetchCut M V r.1 Finset.univ ∅).2
      ≤ 1024*((n+m)*min n m)) := rfl

theorem dense_preparation : SpecGate.dense_preparationStmt :=
  @Run.dense_preparation

end

section
open Run Hereditary SparseGraph

theorem online_race_rfl :
    SpecGate.online_raceStmt =
    (∀ {n m : ℕ} (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (D : List (Rows n)) (k : ℕ),
    let ws := D.map (fun d => spawn M s [d])
    let js := D.map (fun d => launch M s [d])
    online L k ws = clock L js k 0 ∧
    ∀ c, atTick c (ws.map describe) = atTick c js) := rfl

theorem online_race : SpecGate.online_raceStmt :=
  @Run.online_race

end

section
open Run Hereditary SparseGraph

theorem whole_loop_rfl :
    SpecGate.whole_loopStmt =
    (∀ {n m : ℕ} (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n)
    (_hn : 0 < n) (_hm : 0 < m) (_sm : Small M) (_hd : Downward (inactive A) L)
    (_fit : FitsInput u M (inactive A)),
    let j := start u A M L
    LegalLog (inactive A) (support M) j.qs ∧ n*j.qs.length ≤ j.ticks ∧
    j.ticks ≤ 400*(n*m) ∧
    (j.out = none → ¬ TreeExists A M L) ∧
    ∀ t, j.out = some t → solution A M L t) := rfl

theorem whole_loop : SpecGate.whole_loopStmt :=
  @Run.whole_loop

end

section
open Run Hereditary SparseGraph

theorem emission_rfl :
    SpecGate.emissionStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (_hd : Downward (inactive A) L) (_h : solution A M L s),
    let T := buildCompactTree A M (loss s.H)
    let p := printTree A M s.H
    Output M L T ∧ p.parent = T.parent ∧ p.last = T.rowVertex ∧
      p.work ≤ 2+n+2*m+2*m*(12+12*n)) := rfl

theorem emission : SpecGate.emissionStmt :=
  @Run.emission

end

section
open Run Hereditary SparseGraph

theorem whole_dense_rfl :
    SpecGate.whole_denseStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n)
    (_hn : 0 < n) (_hm : 0 < m) (_hd : Downward (inactive A) L),
    let r := execute (dense n) A M L
    Complete M L r ∧ r.queries.length ≤ 400*m ∧
    r.work ≤ 6600000*(n*m*min n m) ∧ r.space ≤ 4096*(n*m)) := rfl

theorem whole_dense : SpecGate.whole_denseStmt :=
  @Run.whole_dense

end

section
open Run Hereditary SparseGraph

theorem whole_interval_rfl :
    SpecGate.whole_intervalStmt =
    (∀ {n m : ℕ} (ρ : Fin n ≃ Fin n) (A : Fin m → Bool) (M : Bank n m)
    (L : Rule (Fin m) n) (_hn : 0 < n) (_hm : 0 < m) (_hd : Downward (inactive A) L)
    (_fit : ∀ i ∈ inactive A, Intervals.TwoRuns (fun x => (ρ x).val) (support M i)),
    let r := execute (ordered ρ) A M L
    Complete M L r ∧ r.queries.length ≤ 400*m ∧
    r.work ≤ 6600000*(n*m) ∧ r.space ≤ 4096*(n*m)) := rfl

theorem whole_interval : SpecGate.whole_intervalStmt :=
  @Run.whole_interval

end

section
open Run Hereditary SparseGraph

theorem checked_order_rfl :
    SpecGate.checked_orderStmt =
    (∀ {n m : ℕ} (ρ : Fin n ≃ Fin n) (A : Fin m → Bool) (M : Bank n m)
    (L : Rule (Fin m) n) (_hn : 0 < n) (_hm : 0 < m) (_hd : Downward (inactive A) L),
    let z := checked ρ A M L
    z.2 ≤ 6600007*(n*m) ∧
    (z.1.isSome = true ↔ ∀ i ∈ inactive A,
      Intervals.TwoRuns (fun x => (ρ x).val) (support M i)) ∧
    ∀ r, z.1 = some r → Complete M L r ∧ r.queries.length ≤ 400*m ∧ r.space ≤ 4096*(n*m)) := rfl

theorem checked_order : SpecGate.checked_orderStmt :=
  @Run.checked_order

end

section
open Run Hereditary SparseGraph

theorem one_call_run_rfl :
    SpecGate.one_call_runStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Bank n m) (_hn : 0 < n) (_hm : 0 < m),
    let answer := recognize n m (fun _ => false) (Intervals.masked A M)
    (answer = none → ∀ L, ¬ TreeExists A M L) ∧
    (answer.isSome = true → ∃ ρ : Fin n ≃ Fin n,
      ∀ L, Downward (inactive A) L →
        let z := checked ρ A M L
        z.2 ≤ 6600007*(n*m) ∧ ∃ r, z.1 = some r ∧ Complete M L r ∧
          r.queries.length ≤ 400*m ∧ r.space ≤ 4096*(n*m))) := rfl

theorem one_call_run : SpecGate.one_call_runStmt :=
  @Run.one_call_run

end

section
open Expanded Counterexamples

theorem expanded_active_rfl :
    SpecGate.expanded_activeStmt =
    (∀ (k : ℕ),
    Fails true (F 0) 1 ∧ Fails true (F (k+1)) (2*activeCalls k+2) ∧
    Fails true (F k) (3*2^k-2) ∧
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (Search.cycleData k)) := rfl

theorem expanded_active : SpecGate.expanded_activeStmt :=
  @Expanded.expanded_active

end

section
open Expanded Counterexamples

theorem expanded_ordinary_rfl :
    SpecGate.expanded_ordinaryStmt =
    (∀ (k : ℕ),
    HasZeroRootPersistentTree (5+4*k) (5+3*k) (Search.data k) ∧
    FailedTrial false (K k) (star (width k)) (ordinaryCalls k) ∧
    2^k ≤ ordinaryCalls k ∧ ordinaryCalls 0 = 5 ∧
    Search.initialTrial false 3 (Search.readAll (Search.data 0)) [24] = (false,5)) := rfl

theorem expanded_ordinary : SpecGate.expanded_ordinaryStmt :=
  @Expanded.expanded_ordinary

end

section
open Expanded Counterexamples

theorem full_inputs_rfl :
    SpecGate.full_inputsStmt =
    (∀ (k : ℕ),
    Reads (F k) (Search.cycleData k) ∧ Reads (K k) (Search.data k) ∧
    Fails true (F k) (3*2^k-2) ∧
    ∃ n, 2^k ≤ n ∧ FailedTrial false (K k) (star (width k)) n) := rfl

theorem full_inputs : SpecGate.full_inputsStmt :=
  @Expanded.full_inputs

end

section
open Karp BitVerifier

theorem graph_karp_rfl :
    SpecGate.graph_karpStmt =
    (∀ (t : ℕ),
    InNP (problem (t+2)) ∧
    ∀ x : Input,
      let b := t+2
      let z := reduce b x
      MatchingFormat b z.1 ∧
      volume z.1 ≤ Karp.quadratic b x ∧ z.2 ≤ Karp.quadratic b x ∧
      (Graph3Colorable x → SharedPairwise b z.1) ∧
      (SharedPairwise b z.1 → Graph3Colorable x) ∧
      (Graph3Colorable x ↔ ∃ B, (run (code b) z.1.1 z.1.2.1
        (bits z.1) B (edges z.1)).1 = true)) := rfl

theorem graph_karp : SpecGate.graph_karpStmt :=
  @Karp.graph_karp

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem verified_bundle :
    SpecGate.Theorem1Stmt ∧
    SpecGate.Theorem1ZeroRootStmt ∧
    SpecGate.theorem1_full_polytimeStmt ∧
    SpecGate.Lemma2Stmt ∧
    SpecGate.Lemma3Stmt ∧
    SpecGate.laminar_card_bound_mainStmt ∧
    SpecGate.Theorem4Stmt ∧
    SpecGate.theorem4_close_mainStmt ∧
    SpecGate.Corollary6Stmt ∧
    SpecGate.lemma7_mainStmt ∧
    SpecGate.two_sweep_necessity_mainStmt ∧
    SpecGate.prop74_4x3_mainStmt ∧
    SpecGate.prop74_6x4_mainStmt ∧
    SpecGate.shortcut_5x5_6x6_mainStmt ∧
    SpecGate.infeasible_path_red123_mainStmt ∧
    SpecGate.infeasible_H0_mainStmt ∧
    SpecGate.activeCalls_exact_mainStmt ∧
    SpecGate.Kk_feasible_all_k_mainStmt ∧
    SpecGate.Jk_red123_infeasible_all_k_mainStmt ∧
    SpecGate.exists_2cnf_majority_mainStmt ∧
    SpecGate.three_arms_not_2cnf_mainStmt ∧
    SpecGate.four_arms_helly_mainStmt ∧
    SpecGate.nonvacuity_recognize_yes_and_noStmt ∧
    SpecGate.lemma5_i_componentsStmt ∧
    SpecGate.lemma5_ii_redStmt ∧
    SpecGate.lemma5_ii_blackStmt ∧
    SpecGate.lemma5_iii_full_gainStmt ∧
    SpecGate.lemma5_iv_localStmt ∧
    SpecGate.lemma5_iv_globalStmt ∧
    SpecGate.forcingStmt ∧
    SpecGate.interior_leStmt ∧
    SpecGate.projected_pairStmt ∧
    SpecGate.interior_unionStmt ∧
    SpecGate.extension_containmentStmt ∧
    SpecGate.extensionStmt ∧
    SpecGate.pairwiseStmt ∧
    SpecGate.nonhereditaryStmt ∧
    SpecGate.reconstructStmt ∧
    SpecGate.hereditary_pairsStmt ∧
    SpecGate.short_listStmt ∧
    SpecGate.linear_queriesStmt ∧
    SpecGate.reconstruction_queriesStmt ∧
    SpecGate.synthesisStmt ∧
    SpecGate.uniform_reconstructionStmt ∧
    SpecGate.three_row_lowerStmt ∧
    SpecGate.agreeStmt ∧
    SpecGate.sensitiveStmt ∧
    SpecGate.connected_unionStmt ∧
    SpecGate.Trace.preserveStmt ∧
    SpecGate.safetyStmt ∧
    SpecGate.retry_iffStmt ∧
    SpecGate.full_retriesStmt ∧
    SpecGate.branchingStmt ∧
    SpecGate.nondegenerateStmt ∧
    SpecGate.split_exampleStmt ∧
    SpecGate.empty_activeStmt ∧
    SpecGate.shortcutStmt ∧
    SpecGate.transition_tableStmt ∧
    SpecGate.visitsStmt ∧
    SpecGate.cap_ordersStmt ∧
    SpecGate.positive_first_trialStmt ∧
    SpecGate.batches_specStmt ∧
    SpecGate.candidate_specStmt ∧
    SpecGate.enumerate_specStmt ∧
    SpecGate.executable_retriesStmt ∧
    SpecGate.layer_cellsStmt ∧
    SpecGate.packed_inputStmt ∧
    SpecGate.matrix_callsStmt ∧
    SpecGate.matrix_recurrenceStmt ∧
    SpecGate.arms_okStmt ∧
    SpecGate.arms_countStmt ∧
    SpecGate.arms_tableStmt ∧
    SpecGate.loss_projectionStmt ∧
    SpecGate.gain_projectionStmt ∧
    SpecGate.negative_projectionStmt ∧
    SpecGate.obstructionsStmt ∧
    SpecGate.zeroStmt ∧
    SpecGate.request_iffStmt ∧
    SpecGate.quadraticStmt ∧
    SpecGate.unitStmt ∧
    SpecGate.cap_downStmt ∧
    SpecGate.some_trialStmt ∧
    SpecGate.retireStmt ∧
    SpecGate.loop_specStmt ∧
    SpecGate.recognize_capsStmt ∧
    SpecGate.sweeps_specStmt ∧
    SpecGate.check_specStmt ∧
    SpecGate.retire_specStmt ∧
    SpecGate.pairs_specStmt ∧
    SpecGate.polynomial_scansStmt ∧
    SpecGate.buffer_specStmt ∧
    SpecGate.buffered_eqStmt ∧
    SpecGate.buffered_specStmt ∧
    SpecGate.small_correctStmt ∧
    SpecGate.sweep_specStmt ∧
    SpecGate.trial_specStmt ∧
    SpecGate.build_specStmt ∧
    SpecGate.compile_correctStmt ∧
    SpecGate.eliminate_iffStmt ∧
    SpecGate.solve_correctStmt ∧
    SpecGate.gate_countStmt ∧
    SpecGate.budget_oneStmt ∧
    SpecGate.perfectStmt ∧
    SpecGate.forwardStmt ∧
    SpecGate.reverseStmt ∧
    SpecGate.cell_specStmt ∧
    SpecGate.reductionStmt ∧
    SpecGate.binary_supportsStmt ∧
    SpecGate.dense_workStmt ∧
    SpecGate.multiplicityStmt ∧
    SpecGate.dimensionsStmt ∧
    SpecGate.distinctStmt ∧
    SpecGate.realizeStmt ∧
    SpecGate.antichainStmt ∧
    SpecGate.adversaryStmt ∧
    SpecGate.trim_correctStmt ∧
    SpecGate.differenceStmt ∧
    SpecGate.two_runsStmt ∧
    SpecGate.halve_specStmt ∧
    SpecGate.prefix_resultStmt ∧
    SpecGate.label_prefixStmt ∧
    SpecGate.verify_specStmt ∧
    SpecGate.certificateStmt ∧
    SpecGate.matching_certificateStmt ∧
    SpecGate.encodingStmt ∧
    SpecGate.select_correctStmt ∧
    SpecGate.trafficStmt ∧
    SpecGate.wire_boundStmt ∧
    SpecGate.holes_iffStmt ∧
    SpecGate.inspect_specStmt ∧
    SpecGate.order_checkStmt ∧
    SpecGate.decode_layersStmt ∧
    SpecGate.cycle_impossibleStmt ∧
    SpecGate.cycle_callsStmt ∧
    SpecGate.cycle_recurrenceStmt ∧
    SpecGate.sizesStmt ∧
    SpecGate.encode_specStmt ∧
    SpecGate.encoded_reductionStmt ∧
    SpecGate.inactive_projectionStmt ∧
    SpecGate.one_callStmt ∧
    SpecGate.rectangleStmt ∧
    SpecGate.cell_lowerStmt ∧
    SpecGate.direct_offersStmt ∧
    SpecGate.plan_specStmt ∧
    SpecGate.direct_solverStmt ∧
    SpecGate.direct_reconstructionStmt ∧
    SpecGate.flat_visitStmt ∧
    SpecGate.ordinary_seed_countStmt ∧
    SpecGate.ordinary_cycle_countStmt ∧
    SpecGate.bit_certificateStmt ∧
    SpecGate.shared_encodingStmt ∧
    SpecGate.in_npStmt ∧
    SpecGate.writer_workStmt ∧
    SpecGate.degree_four_karpStmt ∧
    SpecGate.addressed_bitStmt ∧
    SpecGate.mask_closureStmt ∧
    SpecGate.mask_greedyStmt ∧
    SpecGate.table_satStmt ∧
    SpecGate.word_clausesStmt ∧
    SpecGate.word_smallStmt ∧
    SpecGate.sparse_componentsStmt ∧
    SpecGate.hierarchy_updateStmt ∧
    SpecGate.hierarchy_scheduleStmt ∧
    SpecGate.endpoint_encodingStmt ∧
    SpecGate.endpoint_prefixStmt ∧
    SpecGate.deterministic_smallStmt ∧
    SpecGate.encoded_colouringStmt ∧
    SpecGate.counted_reductionStmt ∧
    SpecGate.queue_trialStmt ∧
    SpecGate.queue_resourcesStmt ∧
    SpecGate.flat_policy_countsStmt ∧
    SpecGate.discovery_orderStmt ∧
    SpecGate.discovery_prefixStmt ∧
    SpecGate.rank_projectionStmt ∧
    SpecGate.child_labelsStmt ∧
    SpecGate.child_searchStmt ∧
    SpecGate.interval_crossingsStmt ∧
    SpecGate.forest_ownersStmt ∧
    SpecGate.forest_searchStmt ∧
    SpecGate.install_searchStmt ∧
    SpecGate.profile_countStmt ∧
    SpecGate.redirect_specStmt ∧
    SpecGate.proposalsStmt ∧
    SpecGate.input_labelsStmt ∧
    SpecGate.record_flagsStmt ∧
    SpecGate.complement_lookupStmt ∧
    SpecGate.forest_insertStmt ∧
    SpecGate.bank_capacityStmt ∧
    SpecGate.live_directoryStmt ∧
    SpecGate.interval_cutStmt ∧
    SpecGate.sparse_preparationStmt ∧
    SpecGate.dense_cutStmt ∧
    SpecGate.dense_preparationStmt ∧
    SpecGate.online_raceStmt ∧
    SpecGate.whole_loopStmt ∧
    SpecGate.emissionStmt ∧
    SpecGate.whole_denseStmt ∧
    SpecGate.whole_intervalStmt ∧
    SpecGate.checked_orderStmt ∧
    SpecGate.one_call_runStmt ∧
    SpecGate.expanded_activeStmt ∧
    SpecGate.expanded_ordinaryStmt ∧
    SpecGate.full_inputsStmt ∧
    SpecGate.graph_karpStmt :=
  ⟨theorem1_main,
   theorem1_zero_root,
   theorem1_full_polytime,
   lemma2_main,
   lemma3_main,
   laminar_card_bound_main,
   theorem4_main,
   theorem4_close_main,
   corollary6_main,
   lemma7_main,
   two_sweep_necessity_main,
   prop74_4x3_main,
   prop74_6x4_main,
   shortcut_5x5_6x6_main,
   infeasible_path_red123_main,
   infeasible_H0_main,
   activeCalls_exact_main,
   Kk_feasible_all_k_main,
   Jk_red123_infeasible_all_k_main,
   exists_2cnf_majority_main,
   three_arms_not_2cnf_main,
   four_arms_helly_main,
   nonvacuity_recognize_yes_and_no,
   lemma5_i_components,
   lemma5_ii_red,
   lemma5_ii_black,
   lemma5_iii_full_gain,
   lemma5_iv_local,
   lemma5_iv_global,
   forcing,
   interior_le,
   projected_pair,
   interior_union,
   extension_containment,
   extension,
   pairwise,
   nonhereditary,
   reconstruct,
   hereditary_pairs,
   short_list,
   linear_queries,
   reconstruction_queries,
   synthesis,
   uniform_reconstruction,
   three_row_lower,
   agree,
   sensitive,
   connected_union,
   Trace.preserve,
   safety,
   retry_iff,
   full_retries,
   branching,
   nondegenerate,
   split_example,
   empty_active,
   shortcut,
   transition_table,
   visits,
   cap_orders,
   positive_first_trial,
   batches_spec,
   candidate_spec,
   enumerate_spec,
   executable_retries,
   layer_cells,
   packed_input,
   matrix_calls,
   matrix_recurrence,
   arms_ok,
   arms_count,
   arms_table,
   loss_projection,
   gain_projection,
   negative_projection,
   obstructions,
   zero,
   request_iff,
   quadratic,
   unit,
   cap_down,
   some_trial,
   retire,
   loop_spec,
   recognize_caps,
   sweeps_spec,
   check_spec,
   retire_spec,
   pairs_spec,
   polynomial_scans,
   buffer_spec,
   buffered_eq,
   buffered_spec,
   small_correct,
   sweep_spec,
   trial_spec,
   build_spec,
   compile_correct,
   eliminate_iff,
   solve_correct,
   gate_count,
   budget_one,
   perfect,
   forward,
   reverse,
   cell_spec,
   reduction,
   binary_supports,
   dense_work,
   multiplicity,
   dimensions,
   distinct,
   realize,
   antichain,
   adversary,
   trim_correct,
   difference,
   two_runs,
   halve_spec,
   prefix_result,
   label_prefix,
   verify_spec,
   certificate,
   matching_certificate,
   encoding,
   select_correct,
   traffic,
   wire_bound,
   holes_iff,
   inspect_spec,
   order_check,
   decode_layers,
   cycle_impossible,
   cycle_calls,
   cycle_recurrence,
   sizes,
   encode_spec,
   encoded_reduction,
   inactive_projection,
   one_call,
   rectangle,
   cell_lower,
   direct_offers,
   plan_spec,
   direct_solver,
   direct_reconstruction,
   flat_visit,
   ordinary_seed_count,
   ordinary_cycle_count,
   bit_certificate,
   shared_encoding,
   in_np,
   writer_work,
   degree_four_karp,
   addressed_bit,
   mask_closure,
   mask_greedy,
   table_sat,
   word_clauses,
   word_small,
   sparse_components,
   hierarchy_update,
   hierarchy_schedule,
   endpoint_encoding,
   endpoint_prefix,
   deterministic_small,
   encoded_colouring,
   counted_reduction,
   queue_trial,
   queue_resources,
   flat_policy_counts,
   discovery_order,
   discovery_prefix,
   rank_projection,
   child_labels,
   child_search,
   interval_crossings,
   forest_owners,
   forest_search,
   install_search,
   profile_count,
   redirect_spec,
   proposals,
   input_labels,
   record_flags,
   complement_lookup,
   forest_insert,
   bank_capacity,
   live_directory,
   interval_cut,
   sparse_preparation,
   dense_cut,
   dense_preparation,
   online_race,
   whole_loop,
   emission,
   whole_dense,
   whole_interval,
   checked_order,
   one_call_run,
   expanded_active,
   expanded_ordinary,
   full_inputs,
   graph_karp⟩

end PersistentPhylogeny.Audit

#print axioms PersistentPhylogeny.MainTheorem.theorem1_main
#print axioms PersistentPhylogeny.MainTheorem.theorem1_zero_root
#print axioms PersistentPhylogeny.MainTheorem.theorem1_full_polytime
#print axioms PersistentPhylogeny.MainTheorem.lemma2_main
#print axioms PersistentPhylogeny.MainTheorem.lemma3_main
#print axioms PersistentPhylogeny.MainTheorem.laminar_card_bound_main
#print axioms PersistentPhylogeny.MainTheorem.theorem4_main
#print axioms PersistentPhylogeny.MainTheorem.theorem4_close_main
#print axioms PersistentPhylogeny.MainTheorem.corollary6_main
#print axioms PersistentPhylogeny.MainTheorem.lemma7_main
#print axioms PersistentPhylogeny.MainTheorem.two_sweep_necessity_main
#print axioms PersistentPhylogeny.MainTheorem.prop74_4x3_main
#print axioms PersistentPhylogeny.MainTheorem.prop74_6x4_main
#print axioms PersistentPhylogeny.MainTheorem.shortcut_5x5_6x6_main
#print axioms PersistentPhylogeny.MainTheorem.infeasible_path_red123_main
#print axioms PersistentPhylogeny.MainTheorem.infeasible_H0_main
#print axioms PersistentPhylogeny.MainTheorem.activeCalls_exact_main
#print axioms PersistentPhylogeny.MainTheorem.Kk_feasible_all_k_main
#print axioms PersistentPhylogeny.MainTheorem.Jk_red123_infeasible_all_k_main
#print axioms PersistentPhylogeny.MainTheorem.exists_2cnf_majority_main
#print axioms PersistentPhylogeny.MainTheorem.three_arms_not_2cnf_main
#print axioms PersistentPhylogeny.MainTheorem.four_arms_helly_main
#print axioms PersistentPhylogeny.MainTheorem.spec_gate_rfl_theorem1
#print axioms PersistentPhylogeny.MainTheorem.spec_gate_rfl_lemma2
#print axioms PersistentPhylogeny.MainTheorem.spec_gate_rfl_lemma3
#print axioms PersistentPhylogeny.MainTheorem.spec_gate_rfl_theorem4
#print axioms PersistentPhylogeny.MainTheorem.spec_gate_rfl_corollary6
#print axioms PersistentPhylogeny.MainTheorem.nonvacuity_recognize_yes_and_no
#print axioms PersistentPhylogeny.SpecGate.theorem1_main_rfl
#print axioms PersistentPhylogeny.Audit.theorem1_main_rfl
#print axioms PersistentPhylogeny.Audit.theorem1_main
#print axioms PersistentPhylogeny.SpecGate.theorem1_zero_root_rfl
#print axioms PersistentPhylogeny.Audit.theorem1_zero_root_rfl
#print axioms PersistentPhylogeny.Audit.theorem1_zero_root
#print axioms PersistentPhylogeny.SpecGate.theorem1_full_polytime_rfl
#print axioms PersistentPhylogeny.Audit.theorem1_full_polytime_rfl
#print axioms PersistentPhylogeny.Audit.theorem1_full_polytime
#print axioms PersistentPhylogeny.SpecGate.lemma2_main_rfl
#print axioms PersistentPhylogeny.Audit.lemma2_main_rfl
#print axioms PersistentPhylogeny.Audit.lemma2_main
#print axioms PersistentPhylogeny.SpecGate.lemma3_main_rfl
#print axioms PersistentPhylogeny.Audit.lemma3_main_rfl
#print axioms PersistentPhylogeny.Audit.lemma3_main
#print axioms PersistentPhylogeny.SpecGate.laminar_card_bound_main_rfl
#print axioms PersistentPhylogeny.Audit.laminar_card_bound_main_rfl
#print axioms PersistentPhylogeny.Audit.laminar_card_bound_main
#print axioms PersistentPhylogeny.SpecGate.theorem4_main_rfl
#print axioms PersistentPhylogeny.Audit.theorem4_main_rfl
#print axioms PersistentPhylogeny.Audit.theorem4_main
#print axioms PersistentPhylogeny.SpecGate.theorem4_close_main_rfl
#print axioms PersistentPhylogeny.Audit.theorem4_close_main_rfl
#print axioms PersistentPhylogeny.Audit.theorem4_close_main
#print axioms PersistentPhylogeny.SpecGate.corollary6_main_rfl
#print axioms PersistentPhylogeny.Audit.corollary6_main_rfl
#print axioms PersistentPhylogeny.Audit.corollary6_main
#print axioms PersistentPhylogeny.SpecGate.lemma7_main_rfl
#print axioms PersistentPhylogeny.Audit.lemma7_main_rfl
#print axioms PersistentPhylogeny.Audit.lemma7_main
#print axioms PersistentPhylogeny.SpecGate.two_sweep_necessity_main_rfl
#print axioms PersistentPhylogeny.Audit.two_sweep_necessity_main_rfl
#print axioms PersistentPhylogeny.Audit.two_sweep_necessity_main
#print axioms PersistentPhylogeny.SpecGate.prop74_4x3_main_rfl
#print axioms PersistentPhylogeny.Audit.prop74_4x3_main_rfl
#print axioms PersistentPhylogeny.Audit.prop74_4x3_main
#print axioms PersistentPhylogeny.SpecGate.prop74_6x4_main_rfl
#print axioms PersistentPhylogeny.Audit.prop74_6x4_main_rfl
#print axioms PersistentPhylogeny.Audit.prop74_6x4_main
#print axioms PersistentPhylogeny.SpecGate.shortcut_5x5_6x6_main_rfl
#print axioms PersistentPhylogeny.Audit.shortcut_5x5_6x6_main_rfl
#print axioms PersistentPhylogeny.Audit.shortcut_5x5_6x6_main
#print axioms PersistentPhylogeny.SpecGate.infeasible_path_red123_main_rfl
#print axioms PersistentPhylogeny.Audit.infeasible_path_red123_main_rfl
#print axioms PersistentPhylogeny.Audit.infeasible_path_red123_main
#print axioms PersistentPhylogeny.SpecGate.infeasible_H0_main_rfl
#print axioms PersistentPhylogeny.Audit.infeasible_H0_main_rfl
#print axioms PersistentPhylogeny.Audit.infeasible_H0_main
#print axioms PersistentPhylogeny.SpecGate.activeCalls_exact_main_rfl
#print axioms PersistentPhylogeny.Audit.activeCalls_exact_main_rfl
#print axioms PersistentPhylogeny.Audit.activeCalls_exact_main
#print axioms PersistentPhylogeny.SpecGate.Kk_feasible_all_k_main_rfl
#print axioms PersistentPhylogeny.Audit.Kk_feasible_all_k_main_rfl
#print axioms PersistentPhylogeny.Audit.Kk_feasible_all_k_main
#print axioms PersistentPhylogeny.SpecGate.Jk_red123_infeasible_all_k_main_rfl
#print axioms PersistentPhylogeny.Audit.Jk_red123_infeasible_all_k_main_rfl
#print axioms PersistentPhylogeny.Audit.Jk_red123_infeasible_all_k_main
#print axioms PersistentPhylogeny.SpecGate.exists_2cnf_majority_main_rfl
#print axioms PersistentPhylogeny.Audit.exists_2cnf_majority_main_rfl
#print axioms PersistentPhylogeny.Audit.exists_2cnf_majority_main
#print axioms PersistentPhylogeny.SpecGate.three_arms_not_2cnf_main_rfl
#print axioms PersistentPhylogeny.Audit.three_arms_not_2cnf_main_rfl
#print axioms PersistentPhylogeny.Audit.three_arms_not_2cnf_main
#print axioms PersistentPhylogeny.SpecGate.four_arms_helly_main_rfl
#print axioms PersistentPhylogeny.Audit.four_arms_helly_main_rfl
#print axioms PersistentPhylogeny.Audit.four_arms_helly_main
#print axioms PersistentPhylogeny.SpecGate.nonvacuity_recognize_yes_and_no_rfl
#print axioms PersistentPhylogeny.Audit.nonvacuity_recognize_yes_and_no_rfl
#print axioms PersistentPhylogeny.Audit.nonvacuity_recognize_yes_and_no
#print axioms PersistentPhylogeny.lemma5_i_components
#print axioms PersistentPhylogeny.SpecGate.lemma5_i_components_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_i_components_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_i_components
#print axioms PersistentPhylogeny.lemma5_ii_red
#print axioms PersistentPhylogeny.SpecGate.lemma5_ii_red_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_ii_red_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_ii_red
#print axioms PersistentPhylogeny.lemma5_ii_black
#print axioms PersistentPhylogeny.SpecGate.lemma5_ii_black_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_ii_black_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_ii_black
#print axioms PersistentPhylogeny.lemma5_iii_full_gain
#print axioms PersistentPhylogeny.SpecGate.lemma5_iii_full_gain_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_iii_full_gain_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_iii_full_gain
#print axioms PersistentPhylogeny.lemma5_iv_local
#print axioms PersistentPhylogeny.SpecGate.lemma5_iv_local_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_iv_local_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_iv_local
#print axioms PersistentPhylogeny.lemma5_iv_global
#print axioms PersistentPhylogeny.SpecGate.lemma5_iv_global_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_iv_global_rfl
#print axioms PersistentPhylogeny.Audit.lemma5_iv_global
#print axioms PersistentPhylogeny.Hereditary.forcing
#print axioms PersistentPhylogeny.SpecGate.forcing_rfl
#print axioms PersistentPhylogeny.Audit.forcing_rfl
#print axioms PersistentPhylogeny.Audit.forcing
#print axioms PersistentPhylogeny.Hereditary.interior_le
#print axioms PersistentPhylogeny.SpecGate.interior_le_rfl
#print axioms PersistentPhylogeny.Audit.interior_le_rfl
#print axioms PersistentPhylogeny.Audit.interior_le
#print axioms PersistentPhylogeny.Hereditary.projected_pair
#print axioms PersistentPhylogeny.SpecGate.projected_pair_rfl
#print axioms PersistentPhylogeny.Audit.projected_pair_rfl
#print axioms PersistentPhylogeny.Audit.projected_pair
#print axioms PersistentPhylogeny.Hereditary.interior_union
#print axioms PersistentPhylogeny.SpecGate.interior_union_rfl
#print axioms PersistentPhylogeny.Audit.interior_union_rfl
#print axioms PersistentPhylogeny.Audit.interior_union
#print axioms PersistentPhylogeny.Hereditary.extension_containment
#print axioms PersistentPhylogeny.SpecGate.extension_containment_rfl
#print axioms PersistentPhylogeny.Audit.extension_containment_rfl
#print axioms PersistentPhylogeny.Audit.extension_containment
#print axioms PersistentPhylogeny.Hereditary.extension
#print axioms PersistentPhylogeny.SpecGate.extension_rfl
#print axioms PersistentPhylogeny.Audit.extension_rfl
#print axioms PersistentPhylogeny.Audit.extension
#print axioms PersistentPhylogeny.Hereditary.pairwise
#print axioms PersistentPhylogeny.SpecGate.pairwise_rfl
#print axioms PersistentPhylogeny.Audit.pairwise_rfl
#print axioms PersistentPhylogeny.Audit.pairwise
#print axioms PersistentPhylogeny.Hereditary.nonhereditary
#print axioms PersistentPhylogeny.SpecGate.nonhereditary_rfl
#print axioms PersistentPhylogeny.Audit.nonhereditary_rfl
#print axioms PersistentPhylogeny.Audit.nonhereditary
#print axioms PersistentPhylogeny.Hereditary.reconstruct
#print axioms PersistentPhylogeny.SpecGate.reconstruct_rfl
#print axioms PersistentPhylogeny.Audit.reconstruct_rfl
#print axioms PersistentPhylogeny.Audit.reconstruct
#print axioms PersistentPhylogeny.Hereditary.hereditary_pairs
#print axioms PersistentPhylogeny.SpecGate.hereditary_pairs_rfl
#print axioms PersistentPhylogeny.Audit.hereditary_pairs_rfl
#print axioms PersistentPhylogeny.Audit.hereditary_pairs
#print axioms PersistentPhylogeny.Hereditary.short_list
#print axioms PersistentPhylogeny.SpecGate.short_list_rfl
#print axioms PersistentPhylogeny.Audit.short_list_rfl
#print axioms PersistentPhylogeny.Audit.short_list
#print axioms PersistentPhylogeny.Hereditary.linear_queries
#print axioms PersistentPhylogeny.SpecGate.linear_queries_rfl
#print axioms PersistentPhylogeny.Audit.linear_queries_rfl
#print axioms PersistentPhylogeny.Audit.linear_queries
#print axioms PersistentPhylogeny.Hereditary.reconstruction_queries
#print axioms PersistentPhylogeny.SpecGate.reconstruction_queries_rfl
#print axioms PersistentPhylogeny.Audit.reconstruction_queries_rfl
#print axioms PersistentPhylogeny.Audit.reconstruction_queries
#print axioms PersistentPhylogeny.Uniform.synthesis
#print axioms PersistentPhylogeny.SpecGate.synthesis_rfl
#print axioms PersistentPhylogeny.Audit.synthesis_rfl
#print axioms PersistentPhylogeny.Audit.synthesis
#print axioms PersistentPhylogeny.Uniform.uniform_reconstruction
#print axioms PersistentPhylogeny.SpecGate.uniform_reconstruction_rfl
#print axioms PersistentPhylogeny.Audit.uniform_reconstruction_rfl
#print axioms PersistentPhylogeny.Audit.uniform_reconstruction
#print axioms PersistentPhylogeny.Hereditary.three_row_lower
#print axioms PersistentPhylogeny.SpecGate.three_row_lower_rfl
#print axioms PersistentPhylogeny.Audit.three_row_lower_rfl
#print axioms PersistentPhylogeny.Audit.three_row_lower
#print axioms PersistentPhylogeny.Decision.agree
#print axioms PersistentPhylogeny.SpecGate.agree_rfl
#print axioms PersistentPhylogeny.Audit.agree_rfl
#print axioms PersistentPhylogeny.Audit.agree
#print axioms PersistentPhylogeny.Decision.sensitive
#print axioms PersistentPhylogeny.SpecGate.sensitive_rfl
#print axioms PersistentPhylogeny.Audit.sensitive_rfl
#print axioms PersistentPhylogeny.Audit.sensitive
#print axioms PersistentPhylogeny.Hereditary.connected_union
#print axioms PersistentPhylogeny.SpecGate.connected_union_rfl
#print axioms PersistentPhylogeny.Audit.connected_union_rfl
#print axioms PersistentPhylogeny.Audit.connected_union
#print axioms PersistentPhylogeny.Ordinary.Trace.preserve
#print axioms PersistentPhylogeny.SpecGate.Trace.preserve_rfl
#print axioms PersistentPhylogeny.Audit.Trace.preserve_rfl
#print axioms PersistentPhylogeny.Audit.Trace.preserve
#print axioms PersistentPhylogeny.Ordinary.safety
#print axioms PersistentPhylogeny.SpecGate.safety_rfl
#print axioms PersistentPhylogeny.Audit.safety_rfl
#print axioms PersistentPhylogeny.Audit.safety
#print axioms PersistentPhylogeny.Ordinary.retry_iff
#print axioms PersistentPhylogeny.SpecGate.retry_iff_rfl
#print axioms PersistentPhylogeny.Audit.retry_iff_rfl
#print axioms PersistentPhylogeny.Audit.retry_iff
#print axioms PersistentPhylogeny.Ordinary.full_retries
#print axioms PersistentPhylogeny.SpecGate.full_retries_rfl
#print axioms PersistentPhylogeny.Audit.full_retries_rfl
#print axioms PersistentPhylogeny.Audit.full_retries
#print axioms PersistentPhylogeny.Search.branching
#print axioms PersistentPhylogeny.SpecGate.branching_rfl
#print axioms PersistentPhylogeny.Audit.branching_rfl
#print axioms PersistentPhylogeny.Audit.branching
#print axioms PersistentPhylogeny.Search.nondegenerate
#print axioms PersistentPhylogeny.SpecGate.nondegenerate_rfl
#print axioms PersistentPhylogeny.Audit.nondegenerate_rfl
#print axioms PersistentPhylogeny.Audit.nondegenerate
#print axioms PersistentPhylogeny.Search.split_example
#print axioms PersistentPhylogeny.SpecGate.split_example_rfl
#print axioms PersistentPhylogeny.Audit.split_example_rfl
#print axioms PersistentPhylogeny.Audit.split_example
#print axioms PersistentPhylogeny.Search.empty_active
#print axioms PersistentPhylogeny.SpecGate.empty_active_rfl
#print axioms PersistentPhylogeny.Audit.empty_active_rfl
#print axioms PersistentPhylogeny.Audit.empty_active
#print axioms PersistentPhylogeny.Search.shortcut
#print axioms PersistentPhylogeny.SpecGate.shortcut_rfl
#print axioms PersistentPhylogeny.Audit.shortcut_rfl
#print axioms PersistentPhylogeny.Audit.shortcut
#print axioms PersistentPhylogeny.Search.transition_table
#print axioms PersistentPhylogeny.SpecGate.transition_table_rfl
#print axioms PersistentPhylogeny.Audit.transition_table_rfl
#print axioms PersistentPhylogeny.Audit.transition_table
#print axioms PersistentPhylogeny.Search.visits
#print axioms PersistentPhylogeny.SpecGate.visits_rfl
#print axioms PersistentPhylogeny.Audit.visits_rfl
#print axioms PersistentPhylogeny.Audit.visits
#print axioms PersistentPhylogeny.Search.cap_orders
#print axioms PersistentPhylogeny.SpecGate.cap_orders_rfl
#print axioms PersistentPhylogeny.Audit.cap_orders_rfl
#print axioms PersistentPhylogeny.Audit.cap_orders
#print axioms PersistentPhylogeny.Search.positive_first_trial
#print axioms PersistentPhylogeny.SpecGate.positive_first_trial_rfl
#print axioms PersistentPhylogeny.Audit.positive_first_trial_rfl
#print axioms PersistentPhylogeny.Audit.positive_first_trial
#print axioms PersistentPhylogeny.Ordinary.batches_spec
#print axioms PersistentPhylogeny.SpecGate.batches_spec_rfl
#print axioms PersistentPhylogeny.Audit.batches_spec_rfl
#print axioms PersistentPhylogeny.Audit.batches_spec
#print axioms PersistentPhylogeny.Ordinary.candidate_spec
#print axioms PersistentPhylogeny.SpecGate.candidate_spec_rfl
#print axioms PersistentPhylogeny.Audit.candidate_spec_rfl
#print axioms PersistentPhylogeny.Audit.candidate_spec
#print axioms PersistentPhylogeny.Ordinary.enumerate_spec
#print axioms PersistentPhylogeny.SpecGate.enumerate_spec_rfl
#print axioms PersistentPhylogeny.Audit.enumerate_spec_rfl
#print axioms PersistentPhylogeny.Audit.enumerate_spec
#print axioms PersistentPhylogeny.Ordinary.executable_retries
#print axioms PersistentPhylogeny.SpecGate.executable_retries_rfl
#print axioms PersistentPhylogeny.Audit.executable_retries_rfl
#print axioms PersistentPhylogeny.Audit.executable_retries
#print axioms PersistentPhylogeny.Search.layer_cells
#print axioms PersistentPhylogeny.SpecGate.layer_cells_rfl
#print axioms PersistentPhylogeny.Audit.layer_cells_rfl
#print axioms PersistentPhylogeny.Audit.layer_cells
#print axioms PersistentPhylogeny.Search.packed_input
#print axioms PersistentPhylogeny.SpecGate.packed_input_rfl
#print axioms PersistentPhylogeny.Audit.packed_input_rfl
#print axioms PersistentPhylogeny.Audit.packed_input
#print axioms PersistentPhylogeny.Search.matrix_calls
#print axioms PersistentPhylogeny.SpecGate.matrix_calls_rfl
#print axioms PersistentPhylogeny.Audit.matrix_calls_rfl
#print axioms PersistentPhylogeny.Audit.matrix_calls
#print axioms PersistentPhylogeny.Search.matrix_recurrence
#print axioms PersistentPhylogeny.SpecGate.matrix_recurrence_rfl
#print axioms PersistentPhylogeny.Audit.matrix_recurrence_rfl
#print axioms PersistentPhylogeny.Audit.matrix_recurrence
#print axioms PersistentPhylogeny.Blocks.arms_ok
#print axioms PersistentPhylogeny.SpecGate.arms_ok_rfl
#print axioms PersistentPhylogeny.Audit.arms_ok_rfl
#print axioms PersistentPhylogeny.Audit.arms_ok
#print axioms PersistentPhylogeny.Blocks.arms_count
#print axioms PersistentPhylogeny.SpecGate.arms_count_rfl
#print axioms PersistentPhylogeny.Audit.arms_count_rfl
#print axioms PersistentPhylogeny.Audit.arms_count
#print axioms PersistentPhylogeny.Blocks.arms_table
#print axioms PersistentPhylogeny.SpecGate.arms_table_rfl
#print axioms PersistentPhylogeny.Audit.arms_table_rfl
#print axioms PersistentPhylogeny.Audit.arms_table
#print axioms PersistentPhylogeny.Blocks.loss_projection
#print axioms PersistentPhylogeny.SpecGate.loss_projection_rfl
#print axioms PersistentPhylogeny.Audit.loss_projection_rfl
#print axioms PersistentPhylogeny.Audit.loss_projection
#print axioms PersistentPhylogeny.Blocks.gain_projection
#print axioms PersistentPhylogeny.SpecGate.gain_projection_rfl
#print axioms PersistentPhylogeny.Audit.gain_projection_rfl
#print axioms PersistentPhylogeny.Audit.gain_projection
#print axioms PersistentPhylogeny.Blocks.negative_projection
#print axioms PersistentPhylogeny.SpecGate.negative_projection_rfl
#print axioms PersistentPhylogeny.Audit.negative_projection_rfl
#print axioms PersistentPhylogeny.Audit.negative_projection
#print axioms PersistentPhylogeny.Blocks.obstructions
#print axioms PersistentPhylogeny.SpecGate.obstructions_rfl
#print axioms PersistentPhylogeny.Audit.obstructions_rfl
#print axioms PersistentPhylogeny.Audit.obstructions
#print axioms PersistentPhylogeny.UnitBudget.zero
#print axioms PersistentPhylogeny.SpecGate.zero_rfl
#print axioms PersistentPhylogeny.Audit.zero_rfl
#print axioms PersistentPhylogeny.Audit.zero
#print axioms PersistentPhylogeny.UnitBudget.request_iff
#print axioms PersistentPhylogeny.SpecGate.request_iff_rfl
#print axioms PersistentPhylogeny.Audit.request_iff_rfl
#print axioms PersistentPhylogeny.Audit.request_iff
#print axioms PersistentPhylogeny.UnitBudget.quadratic
#print axioms PersistentPhylogeny.SpecGate.quadratic_rfl
#print axioms PersistentPhylogeny.Audit.quadratic_rfl
#print axioms PersistentPhylogeny.Audit.quadratic
#print axioms PersistentPhylogeny.UnitBudget.unit
#print axioms PersistentPhylogeny.SpecGate.unit_rfl
#print axioms PersistentPhylogeny.Audit.unit_rfl
#print axioms PersistentPhylogeny.Audit.unit
#print axioms PersistentPhylogeny.UnitBudget.cap_down
#print axioms PersistentPhylogeny.SpecGate.cap_down_rfl
#print axioms PersistentPhylogeny.Audit.cap_down_rfl
#print axioms PersistentPhylogeny.Audit.cap_down
#print axioms PersistentPhylogeny.Greedy.some_trial
#print axioms PersistentPhylogeny.SpecGate.some_trial_rfl
#print axioms PersistentPhylogeny.Audit.some_trial_rfl
#print axioms PersistentPhylogeny.Audit.some_trial
#print axioms PersistentPhylogeny.Greedy.retire
#print axioms PersistentPhylogeny.SpecGate.retire_rfl
#print axioms PersistentPhylogeny.Audit.retire_rfl
#print axioms PersistentPhylogeny.Audit.retire
#print axioms PersistentPhylogeny.Greedy.loop_spec
#print axioms PersistentPhylogeny.SpecGate.loop_spec_rfl
#print axioms PersistentPhylogeny.Audit.loop_spec_rfl
#print axioms PersistentPhylogeny.Audit.loop_spec
#print axioms PersistentPhylogeny.Greedy.recognize_caps
#print axioms PersistentPhylogeny.SpecGate.recognize_caps_rfl
#print axioms PersistentPhylogeny.Audit.recognize_caps_rfl
#print axioms PersistentPhylogeny.Audit.recognize_caps
#print axioms PersistentPhylogeny.Sweeps.sweeps_spec
#print axioms PersistentPhylogeny.SpecGate.sweeps_spec_rfl
#print axioms PersistentPhylogeny.Audit.sweeps_spec_rfl
#print axioms PersistentPhylogeny.Audit.sweeps_spec
#print axioms PersistentPhylogeny.Sweeps.check_spec
#print axioms PersistentPhylogeny.SpecGate.check_spec_rfl
#print axioms PersistentPhylogeny.Audit.check_spec_rfl
#print axioms PersistentPhylogeny.Audit.check_spec
#print axioms PersistentPhylogeny.BudgetWork.retire_spec
#print axioms PersistentPhylogeny.SpecGate.retire_spec_rfl
#print axioms PersistentPhylogeny.Audit.retire_spec_rfl
#print axioms PersistentPhylogeny.Audit.retire_spec
#print axioms PersistentPhylogeny.BudgetWork.pairs_spec
#print axioms PersistentPhylogeny.SpecGate.pairs_spec_rfl
#print axioms PersistentPhylogeny.Audit.pairs_spec_rfl
#print axioms PersistentPhylogeny.Audit.pairs_spec
#print axioms PersistentPhylogeny.BudgetWork.polynomial_scans
#print axioms PersistentPhylogeny.SpecGate.polynomial_scans_rfl
#print axioms PersistentPhylogeny.Audit.polynomial_scans_rfl
#print axioms PersistentPhylogeny.Audit.polynomial_scans
#print axioms PersistentPhylogeny.Elimination.buffer_spec
#print axioms PersistentPhylogeny.SpecGate.buffer_spec_rfl
#print axioms PersistentPhylogeny.Audit.buffer_spec_rfl
#print axioms PersistentPhylogeny.Audit.buffer_spec
#print axioms PersistentPhylogeny.Elimination.buffered_eq
#print axioms PersistentPhylogeny.SpecGate.buffered_eq_rfl
#print axioms PersistentPhylogeny.Audit.buffered_eq_rfl
#print axioms PersistentPhylogeny.Audit.buffered_eq
#print axioms PersistentPhylogeny.Elimination.buffered_spec
#print axioms PersistentPhylogeny.SpecGate.buffered_spec_rfl
#print axioms PersistentPhylogeny.Audit.buffered_spec_rfl
#print axioms PersistentPhylogeny.Audit.buffered_spec
#print axioms PersistentPhylogeny.SmallBudget.small_correct
#print axioms PersistentPhylogeny.SpecGate.small_correct_rfl
#print axioms PersistentPhylogeny.Audit.small_correct_rfl
#print axioms PersistentPhylogeny.Audit.small_correct
#print axioms PersistentPhylogeny.Minimize.sweep_spec
#print axioms PersistentPhylogeny.SpecGate.sweep_spec_rfl
#print axioms PersistentPhylogeny.Audit.sweep_spec_rfl
#print axioms PersistentPhylogeny.Audit.sweep_spec
#print axioms PersistentPhylogeny.Minimize.trial_spec
#print axioms PersistentPhylogeny.SpecGate.trial_spec_rfl
#print axioms PersistentPhylogeny.Audit.trial_spec_rfl
#print axioms PersistentPhylogeny.Audit.trial_spec
#print axioms PersistentPhylogeny.Minimize.build_spec
#print axioms PersistentPhylogeny.SpecGate.build_spec_rfl
#print axioms PersistentPhylogeny.Audit.build_spec_rfl
#print axioms PersistentPhylogeny.Audit.build_spec
#print axioms PersistentPhylogeny.Elimination.compile_correct
#print axioms PersistentPhylogeny.SpecGate.compile_correct_rfl
#print axioms PersistentPhylogeny.Audit.compile_correct_rfl
#print axioms PersistentPhylogeny.Audit.compile_correct
#print axioms PersistentPhylogeny.Elimination.eliminate_iff
#print axioms PersistentPhylogeny.SpecGate.eliminate_iff_rfl
#print axioms PersistentPhylogeny.Audit.eliminate_iff_rfl
#print axioms PersistentPhylogeny.Audit.eliminate_iff
#print axioms PersistentPhylogeny.Elimination.solve_correct
#print axioms PersistentPhylogeny.SpecGate.solve_correct_rfl
#print axioms PersistentPhylogeny.Audit.solve_correct_rfl
#print axioms PersistentPhylogeny.Audit.solve_correct
#print axioms PersistentPhylogeny.Elimination.gate_count
#print axioms PersistentPhylogeny.SpecGate.gate_count_rfl
#print axioms PersistentPhylogeny.Audit.gate_count_rfl
#print axioms PersistentPhylogeny.Audit.gate_count
#print axioms PersistentPhylogeny.Elimination.budget_one
#print axioms PersistentPhylogeny.SpecGate.budget_one_rfl
#print axioms PersistentPhylogeny.Audit.budget_one_rfl
#print axioms PersistentPhylogeny.Audit.budget_one
#print axioms PersistentPhylogeny.Matching.perfect
#print axioms PersistentPhylogeny.SpecGate.perfect_rfl
#print axioms PersistentPhylogeny.Audit.perfect_rfl
#print axioms PersistentPhylogeny.Audit.perfect
#print axioms PersistentPhylogeny.Matching.forward
#print axioms PersistentPhylogeny.SpecGate.forward_rfl
#print axioms PersistentPhylogeny.Audit.forward_rfl
#print axioms PersistentPhylogeny.Audit.forward
#print axioms PersistentPhylogeny.Matching.reverse
#print axioms PersistentPhylogeny.SpecGate.reverse_rfl
#print axioms PersistentPhylogeny.Audit.reverse_rfl
#print axioms PersistentPhylogeny.Audit.reverse
#print axioms PersistentPhylogeny.Matching.cell_spec
#print axioms PersistentPhylogeny.SpecGate.cell_spec_rfl
#print axioms PersistentPhylogeny.Audit.cell_spec_rfl
#print axioms PersistentPhylogeny.Audit.cell_spec
#print axioms PersistentPhylogeny.Matching.reduction
#print axioms PersistentPhylogeny.SpecGate.reduction_rfl
#print axioms PersistentPhylogeny.Audit.reduction_rfl
#print axioms PersistentPhylogeny.Audit.reduction
#print axioms PersistentPhylogeny.Matching.binary_supports
#print axioms PersistentPhylogeny.SpecGate.binary_supports_rfl
#print axioms PersistentPhylogeny.Audit.binary_supports_rfl
#print axioms PersistentPhylogeny.Audit.binary_supports
#print axioms PersistentPhylogeny.Matching.dense_work
#print axioms PersistentPhylogeny.SpecGate.dense_work_rfl
#print axioms PersistentPhylogeny.Audit.dense_work_rfl
#print axioms PersistentPhylogeny.Audit.dense_work
#print axioms PersistentPhylogeny.Matching.multiplicity
#print axioms PersistentPhylogeny.SpecGate.multiplicity_rfl
#print axioms PersistentPhylogeny.Audit.multiplicity_rfl
#print axioms PersistentPhylogeny.Audit.multiplicity
#print axioms PersistentPhylogeny.Matching.dimensions
#print axioms PersistentPhylogeny.SpecGate.dimensions_rfl
#print axioms PersistentPhylogeny.Audit.dimensions_rfl
#print axioms PersistentPhylogeny.Audit.dimensions
#print axioms PersistentPhylogeny.Joint.distinct
#print axioms PersistentPhylogeny.SpecGate.distinct_rfl
#print axioms PersistentPhylogeny.Audit.distinct_rfl
#print axioms PersistentPhylogeny.Audit.distinct
#print axioms PersistentPhylogeny.Joint.realize
#print axioms PersistentPhylogeny.SpecGate.realize_rfl
#print axioms PersistentPhylogeny.Audit.realize_rfl
#print axioms PersistentPhylogeny.Audit.realize
#print axioms PersistentPhylogeny.Joint.antichain
#print axioms PersistentPhylogeny.SpecGate.antichain_rfl
#print axioms PersistentPhylogeny.Audit.antichain_rfl
#print axioms PersistentPhylogeny.Audit.antichain
#print axioms PersistentPhylogeny.Joint.adversary
#print axioms PersistentPhylogeny.SpecGate.adversary_rfl
#print axioms PersistentPhylogeny.Audit.adversary_rfl
#print axioms PersistentPhylogeny.Audit.adversary
#print axioms PersistentPhylogeny.Intervals.trim_correct
#print axioms PersistentPhylogeny.SpecGate.trim_correct_rfl
#print axioms PersistentPhylogeny.Audit.trim_correct_rfl
#print axioms PersistentPhylogeny.Audit.trim_correct
#print axioms PersistentPhylogeny.Intervals.difference
#print axioms PersistentPhylogeny.SpecGate.difference_rfl
#print axioms PersistentPhylogeny.Audit.difference_rfl
#print axioms PersistentPhylogeny.Audit.difference
#print axioms PersistentPhylogeny.Intervals.two_runs
#print axioms PersistentPhylogeny.SpecGate.two_runs_rfl
#print axioms PersistentPhylogeny.Audit.two_runs_rfl
#print axioms PersistentPhylogeny.Audit.two_runs
#print axioms PersistentPhylogeny.Intervals.halve_spec
#print axioms PersistentPhylogeny.SpecGate.halve_spec_rfl
#print axioms PersistentPhylogeny.Audit.halve_spec_rfl
#print axioms PersistentPhylogeny.Audit.halve_spec
#print axioms PersistentPhylogeny.Intervals.prefix_result
#print axioms PersistentPhylogeny.SpecGate.prefix_result_rfl
#print axioms PersistentPhylogeny.Audit.prefix_result_rfl
#print axioms PersistentPhylogeny.Audit.prefix_result
#print axioms PersistentPhylogeny.Intervals.label_prefix
#print axioms PersistentPhylogeny.SpecGate.label_prefix_rfl
#print axioms PersistentPhylogeny.Audit.label_prefix_rfl
#print axioms PersistentPhylogeny.Audit.label_prefix
#print axioms PersistentPhylogeny.Certificates.verify_spec
#print axioms PersistentPhylogeny.SpecGate.verify_spec_rfl
#print axioms PersistentPhylogeny.Audit.verify_spec_rfl
#print axioms PersistentPhylogeny.Audit.verify_spec
#print axioms PersistentPhylogeny.Certificates.certificate
#print axioms PersistentPhylogeny.SpecGate.certificate_rfl
#print axioms PersistentPhylogeny.Audit.certificate_rfl
#print axioms PersistentPhylogeny.Audit.certificate
#print axioms PersistentPhylogeny.Certificates.matching_certificate
#print axioms PersistentPhylogeny.SpecGate.matching_certificate_rfl
#print axioms PersistentPhylogeny.Audit.matching_certificate_rfl
#print axioms PersistentPhylogeny.Audit.matching_certificate
#print axioms PersistentPhylogeny.Intervals.encoding
#print axioms PersistentPhylogeny.SpecGate.encoding_rfl
#print axioms PersistentPhylogeny.Audit.encoding_rfl
#print axioms PersistentPhylogeny.Audit.encoding
#print axioms PersistentPhylogeny.Intervals.select_correct
#print axioms PersistentPhylogeny.SpecGate.select_correct_rfl
#print axioms PersistentPhylogeny.Audit.select_correct_rfl
#print axioms PersistentPhylogeny.Audit.select_correct
#print axioms PersistentPhylogeny.Transport.traffic
#print axioms PersistentPhylogeny.SpecGate.traffic_rfl
#print axioms PersistentPhylogeny.Audit.traffic_rfl
#print axioms PersistentPhylogeny.Audit.traffic
#print axioms PersistentPhylogeny.Transport.wire_bound
#print axioms PersistentPhylogeny.SpecGate.wire_bound_rfl
#print axioms PersistentPhylogeny.Audit.wire_bound_rfl
#print axioms PersistentPhylogeny.Audit.wire_bound
#print axioms PersistentPhylogeny.Intervals.holes_iff
#print axioms PersistentPhylogeny.SpecGate.holes_iff_rfl
#print axioms PersistentPhylogeny.Audit.holes_iff_rfl
#print axioms PersistentPhylogeny.Audit.holes_iff
#print axioms PersistentPhylogeny.Intervals.inspect_spec
#print axioms PersistentPhylogeny.SpecGate.inspect_spec_rfl
#print axioms PersistentPhylogeny.Audit.inspect_spec_rfl
#print axioms PersistentPhylogeny.Audit.inspect_spec
#print axioms PersistentPhylogeny.Intervals.order_check
#print axioms PersistentPhylogeny.SpecGate.order_check_rfl
#print axioms PersistentPhylogeny.Audit.order_check_rfl
#print axioms PersistentPhylogeny.Audit.order_check
#print axioms PersistentPhylogeny.Search.decode_layers
#print axioms PersistentPhylogeny.SpecGate.decode_layers_rfl
#print axioms PersistentPhylogeny.Audit.decode_layers_rfl
#print axioms PersistentPhylogeny.Audit.decode_layers
#print axioms PersistentPhylogeny.Search.cycle_impossible
#print axioms PersistentPhylogeny.SpecGate.cycle_impossible_rfl
#print axioms PersistentPhylogeny.Audit.cycle_impossible_rfl
#print axioms PersistentPhylogeny.Audit.cycle_impossible
#print axioms PersistentPhylogeny.Search.cycle_calls
#print axioms PersistentPhylogeny.SpecGate.cycle_calls_rfl
#print axioms PersistentPhylogeny.Audit.cycle_calls_rfl
#print axioms PersistentPhylogeny.Audit.cycle_calls
#print axioms PersistentPhylogeny.Search.cycle_recurrence
#print axioms PersistentPhylogeny.SpecGate.cycle_recurrence_rfl
#print axioms PersistentPhylogeny.Audit.cycle_recurrence_rfl
#print axioms PersistentPhylogeny.Audit.cycle_recurrence
#print axioms PersistentPhylogeny.Encoding.sizes
#print axioms PersistentPhylogeny.SpecGate.sizes_rfl
#print axioms PersistentPhylogeny.Audit.sizes_rfl
#print axioms PersistentPhylogeny.Audit.sizes
#print axioms PersistentPhylogeny.Encoding.encode_spec
#print axioms PersistentPhylogeny.SpecGate.encode_spec_rfl
#print axioms PersistentPhylogeny.Audit.encode_spec_rfl
#print axioms PersistentPhylogeny.Audit.encode_spec
#print axioms PersistentPhylogeny.Encoding.encoded_reduction
#print axioms PersistentPhylogeny.SpecGate.encoded_reduction_rfl
#print axioms PersistentPhylogeny.Audit.encoded_reduction_rfl
#print axioms PersistentPhylogeny.Audit.encoded_reduction
#print axioms PersistentPhylogeny.Intervals.inactive_projection
#print axioms PersistentPhylogeny.SpecGate.inactive_projection_rfl
#print axioms PersistentPhylogeny.Audit.inactive_projection_rfl
#print axioms PersistentPhylogeny.Audit.inactive_projection
#print axioms PersistentPhylogeny.Intervals.one_call
#print axioms PersistentPhylogeny.SpecGate.one_call_rfl
#print axioms PersistentPhylogeny.Audit.one_call_rfl
#print axioms PersistentPhylogeny.Audit.one_call
#print axioms PersistentPhylogeny.Probes.rectangle
#print axioms PersistentPhylogeny.SpecGate.rectangle_rfl
#print axioms PersistentPhylogeny.Audit.rectangle_rfl
#print axioms PersistentPhylogeny.Audit.rectangle
#print axioms PersistentPhylogeny.Probes.cell_lower
#print axioms PersistentPhylogeny.SpecGate.cell_lower_rfl
#print axioms PersistentPhylogeny.Audit.cell_lower_rfl
#print axioms PersistentPhylogeny.Audit.cell_lower
#print axioms PersistentPhylogeny.Direct.direct_offers
#print axioms PersistentPhylogeny.SpecGate.direct_offers_rfl
#print axioms PersistentPhylogeny.Audit.direct_offers_rfl
#print axioms PersistentPhylogeny.Audit.direct_offers
#print axioms PersistentPhylogeny.Hereditary.plan_spec
#print axioms PersistentPhylogeny.SpecGate.plan_spec_rfl
#print axioms PersistentPhylogeny.Audit.plan_spec_rfl
#print axioms PersistentPhylogeny.Audit.plan_spec
#print axioms PersistentPhylogeny.Direct.direct_solver
#print axioms PersistentPhylogeny.SpecGate.direct_solver_rfl
#print axioms PersistentPhylogeny.Audit.direct_solver_rfl
#print axioms PersistentPhylogeny.Audit.direct_solver
#print axioms PersistentPhylogeny.Uniform.direct_reconstruction
#print axioms PersistentPhylogeny.SpecGate.direct_reconstruction_rfl
#print axioms PersistentPhylogeny.Audit.direct_reconstruction_rfl
#print axioms PersistentPhylogeny.Audit.direct_reconstruction
#print axioms PersistentPhylogeny.Search.flat_visit
#print axioms PersistentPhylogeny.SpecGate.flat_visit_rfl
#print axioms PersistentPhylogeny.Audit.flat_visit_rfl
#print axioms PersistentPhylogeny.Audit.flat_visit
#print axioms PersistentPhylogeny.Search.ordinary_seed_count
#print axioms PersistentPhylogeny.SpecGate.ordinary_seed_count_rfl
#print axioms PersistentPhylogeny.Audit.ordinary_seed_count_rfl
#print axioms PersistentPhylogeny.Audit.ordinary_seed_count
#print axioms PersistentPhylogeny.Search.ordinary_cycle_count
#print axioms PersistentPhylogeny.SpecGate.ordinary_cycle_count_rfl
#print axioms PersistentPhylogeny.Audit.ordinary_cycle_count_rfl
#print axioms PersistentPhylogeny.Audit.ordinary_cycle_count
#print axioms PersistentPhylogeny.BitVerifier.bit_certificate
#print axioms PersistentPhylogeny.SpecGate.bit_certificate_rfl
#print axioms PersistentPhylogeny.Audit.bit_certificate_rfl
#print axioms PersistentPhylogeny.Audit.bit_certificate
#print axioms PersistentPhylogeny.BitVerifier.shared_encoding
#print axioms PersistentPhylogeny.SpecGate.shared_encoding_rfl
#print axioms PersistentPhylogeny.Audit.shared_encoding_rfl
#print axioms PersistentPhylogeny.Audit.shared_encoding
#print axioms PersistentPhylogeny.BitVerifier.in_np
#print axioms PersistentPhylogeny.SpecGate.in_np_rfl
#print axioms PersistentPhylogeny.Audit.in_np_rfl
#print axioms PersistentPhylogeny.Audit.in_np
#print axioms PersistentPhylogeny.BitReduction.writer_work
#print axioms PersistentPhylogeny.SpecGate.writer_work_rfl
#print axioms PersistentPhylogeny.Audit.writer_work_rfl
#print axioms PersistentPhylogeny.Audit.writer_work
#print axioms PersistentPhylogeny.BitReduction.degree_four_karp
#print axioms PersistentPhylogeny.SpecGate.degree_four_karp_rfl
#print axioms PersistentPhylogeny.Audit.degree_four_karp_rfl
#print axioms PersistentPhylogeny.Audit.degree_four_karp
#print axioms PersistentPhylogeny.WordMasks.addressed_bit
#print axioms PersistentPhylogeny.SpecGate.addressed_bit_rfl
#print axioms PersistentPhylogeny.Audit.addressed_bit_rfl
#print axioms PersistentPhylogeny.Audit.addressed_bit
#print axioms PersistentPhylogeny.WordMasks.mask_closure
#print axioms PersistentPhylogeny.SpecGate.mask_closure_rfl
#print axioms PersistentPhylogeny.Audit.mask_closure_rfl
#print axioms PersistentPhylogeny.Audit.mask_closure
#print axioms PersistentPhylogeny.WordMasks.mask_greedy
#print axioms PersistentPhylogeny.SpecGate.mask_greedy_rfl
#print axioms PersistentPhylogeny.Audit.mask_greedy_rfl
#print axioms PersistentPhylogeny.Audit.mask_greedy
#print axioms PersistentPhylogeny.WordSAT.table_sat
#print axioms PersistentPhylogeny.SpecGate.table_sat_rfl
#print axioms PersistentPhylogeny.Audit.table_sat_rfl
#print axioms PersistentPhylogeny.Audit.table_sat
#print axioms PersistentPhylogeny.WordBudget.word_clauses
#print axioms PersistentPhylogeny.SpecGate.word_clauses_rfl
#print axioms PersistentPhylogeny.Audit.word_clauses_rfl
#print axioms PersistentPhylogeny.Audit.word_clauses
#print axioms PersistentPhylogeny.WordBudget.word_small
#print axioms PersistentPhylogeny.SpecGate.word_small_rfl
#print axioms PersistentPhylogeny.Audit.word_small_rfl
#print axioms PersistentPhylogeny.Audit.word_small
#print axioms PersistentPhylogeny.SparseGraph.sparse_components
#print axioms PersistentPhylogeny.SpecGate.sparse_components_rfl
#print axioms PersistentPhylogeny.Audit.sparse_components_rfl
#print axioms PersistentPhylogeny.Audit.sparse_components
#print axioms PersistentPhylogeny.Hierarchy.hierarchy_update
#print axioms PersistentPhylogeny.SpecGate.hierarchy_update_rfl
#print axioms PersistentPhylogeny.Audit.hierarchy_update_rfl
#print axioms PersistentPhylogeny.Audit.hierarchy_update
#print axioms PersistentPhylogeny.Hierarchy.hierarchy_schedule
#print axioms PersistentPhylogeny.SpecGate.hierarchy_schedule_rfl
#print axioms PersistentPhylogeny.Audit.hierarchy_schedule_rfl
#print axioms PersistentPhylogeny.Audit.hierarchy_schedule
#print axioms PersistentPhylogeny.EndpointBank.endpoint_encoding
#print axioms PersistentPhylogeny.SpecGate.endpoint_encoding_rfl
#print axioms PersistentPhylogeny.Audit.endpoint_encoding_rfl
#print axioms PersistentPhylogeny.Audit.endpoint_encoding
#print axioms PersistentPhylogeny.EndpointBank.endpoint_prefix
#print axioms PersistentPhylogeny.SpecGate.endpoint_prefix_rfl
#print axioms PersistentPhylogeny.Audit.endpoint_prefix_rfl
#print axioms PersistentPhylogeny.Audit.endpoint_prefix
#print axioms PersistentPhylogeny.EncodedTime.deterministic_small
#print axioms PersistentPhylogeny.SpecGate.deterministic_small_rfl
#print axioms PersistentPhylogeny.Audit.deterministic_small_rfl
#print axioms PersistentPhylogeny.Audit.deterministic_small
#print axioms PersistentPhylogeny.EncodedTime.encoded_colouring
#print axioms PersistentPhylogeny.SpecGate.encoded_colouring_rfl
#print axioms PersistentPhylogeny.Audit.encoded_colouring_rfl
#print axioms PersistentPhylogeny.Audit.encoded_colouring
#print axioms PersistentPhylogeny.AddressLists.counted_reduction
#print axioms PersistentPhylogeny.SpecGate.counted_reduction_rfl
#print axioms PersistentPhylogeny.Audit.counted_reduction_rfl
#print axioms PersistentPhylogeny.Audit.counted_reduction
#print axioms PersistentPhylogeny.QueueScan.queue_trial
#print axioms PersistentPhylogeny.SpecGate.queue_trial_rfl
#print axioms PersistentPhylogeny.Audit.queue_trial_rfl
#print axioms PersistentPhylogeny.Audit.queue_trial
#print axioms PersistentPhylogeny.QueueScan.queue_resources
#print axioms PersistentPhylogeny.SpecGate.queue_resources_rfl
#print axioms PersistentPhylogeny.Audit.queue_resources_rfl
#print axioms PersistentPhylogeny.Audit.queue_resources
#print axioms PersistentPhylogeny.Search.flat_policy_counts
#print axioms PersistentPhylogeny.SpecGate.flat_policy_counts_rfl
#print axioms PersistentPhylogeny.Audit.flat_policy_counts_rfl
#print axioms PersistentPhylogeny.Audit.flat_policy_counts
#print axioms PersistentPhylogeny.Discovery.discovery_order
#print axioms PersistentPhylogeny.SpecGate.discovery_order_rfl
#print axioms PersistentPhylogeny.Audit.discovery_order_rfl
#print axioms PersistentPhylogeny.Audit.discovery_order
#print axioms PersistentPhylogeny.Discovery.discovery_prefix
#print axioms PersistentPhylogeny.SpecGate.discovery_prefix_rfl
#print axioms PersistentPhylogeny.Audit.discovery_prefix_rfl
#print axioms PersistentPhylogeny.Audit.discovery_prefix
#print axioms PersistentPhylogeny.RankTable.rank_projection
#print axioms PersistentPhylogeny.SpecGate.rank_projection_rfl
#print axioms PersistentPhylogeny.Audit.rank_projection_rfl
#print axioms PersistentPhylogeny.Audit.rank_projection
#print axioms PersistentPhylogeny.ChildRanks.child_labels
#print axioms PersistentPhylogeny.SpecGate.child_labels_rfl
#print axioms PersistentPhylogeny.Audit.child_labels_rfl
#print axioms PersistentPhylogeny.Audit.child_labels
#print axioms PersistentPhylogeny.ChildRanks.child_search
#print axioms PersistentPhylogeny.SpecGate.child_search_rfl
#print axioms PersistentPhylogeny.Audit.child_search_rfl
#print axioms PersistentPhylogeny.Audit.child_search
#print axioms PersistentPhylogeny.IntervalCrossing.interval_crossings
#print axioms PersistentPhylogeny.SpecGate.interval_crossings_rfl
#print axioms PersistentPhylogeny.Audit.interval_crossings_rfl
#print axioms PersistentPhylogeny.Audit.interval_crossings
#print axioms PersistentPhylogeny.ForestOwners.forest_owners
#print axioms PersistentPhylogeny.SpecGate.forest_owners_rfl
#print axioms PersistentPhylogeny.Audit.forest_owners_rfl
#print axioms PersistentPhylogeny.Audit.forest_owners
#print axioms PersistentPhylogeny.ForestOwners.forest_search
#print axioms PersistentPhylogeny.SpecGate.forest_search_rfl
#print axioms PersistentPhylogeny.Audit.forest_search_rfl
#print axioms PersistentPhylogeny.Audit.forest_search
#print axioms PersistentPhylogeny.ForestOwners.install_search
#print axioms PersistentPhylogeny.SpecGate.install_search_rfl
#print axioms PersistentPhylogeny.Audit.install_search_rfl
#print axioms PersistentPhylogeny.Audit.install_search
#print axioms PersistentPhylogeny.Run.profile_count
#print axioms PersistentPhylogeny.SpecGate.profile_count_rfl
#print axioms PersistentPhylogeny.Audit.profile_count_rfl
#print axioms PersistentPhylogeny.Audit.profile_count
#print axioms PersistentPhylogeny.Run.redirect_spec
#print axioms PersistentPhylogeny.SpecGate.redirect_spec_rfl
#print axioms PersistentPhylogeny.Audit.redirect_spec_rfl
#print axioms PersistentPhylogeny.Audit.redirect_spec
#print axioms PersistentPhylogeny.Run.proposals
#print axioms PersistentPhylogeny.SpecGate.proposals_rfl
#print axioms PersistentPhylogeny.Audit.proposals_rfl
#print axioms PersistentPhylogeny.Audit.proposals
#print axioms PersistentPhylogeny.Run.input_labels
#print axioms PersistentPhylogeny.SpecGate.input_labels_rfl
#print axioms PersistentPhylogeny.Audit.input_labels_rfl
#print axioms PersistentPhylogeny.Audit.input_labels
#print axioms PersistentPhylogeny.Run.record_flags
#print axioms PersistentPhylogeny.SpecGate.record_flags_rfl
#print axioms PersistentPhylogeny.Audit.record_flags_rfl
#print axioms PersistentPhylogeny.Audit.record_flags
#print axioms PersistentPhylogeny.Run.complement_lookup
#print axioms PersistentPhylogeny.SpecGate.complement_lookup_rfl
#print axioms PersistentPhylogeny.Audit.complement_lookup_rfl
#print axioms PersistentPhylogeny.Audit.complement_lookup
#print axioms PersistentPhylogeny.Run.forest_insert
#print axioms PersistentPhylogeny.SpecGate.forest_insert_rfl
#print axioms PersistentPhylogeny.Audit.forest_insert_rfl
#print axioms PersistentPhylogeny.Audit.forest_insert
#print axioms PersistentPhylogeny.Run.bank_capacity
#print axioms PersistentPhylogeny.SpecGate.bank_capacity_rfl
#print axioms PersistentPhylogeny.Audit.bank_capacity_rfl
#print axioms PersistentPhylogeny.Audit.bank_capacity
#print axioms PersistentPhylogeny.Run.live_directory
#print axioms PersistentPhylogeny.SpecGate.live_directory_rfl
#print axioms PersistentPhylogeny.Audit.live_directory_rfl
#print axioms PersistentPhylogeny.Audit.live_directory
#print axioms PersistentPhylogeny.Run.interval_cut
#print axioms PersistentPhylogeny.SpecGate.interval_cut_rfl
#print axioms PersistentPhylogeny.Audit.interval_cut_rfl
#print axioms PersistentPhylogeny.Audit.interval_cut
#print axioms PersistentPhylogeny.Run.sparse_preparation
#print axioms PersistentPhylogeny.SpecGate.sparse_preparation_rfl
#print axioms PersistentPhylogeny.Audit.sparse_preparation_rfl
#print axioms PersistentPhylogeny.Audit.sparse_preparation
#print axioms PersistentPhylogeny.Run.dense_cut
#print axioms PersistentPhylogeny.SpecGate.dense_cut_rfl
#print axioms PersistentPhylogeny.Audit.dense_cut_rfl
#print axioms PersistentPhylogeny.Audit.dense_cut
#print axioms PersistentPhylogeny.Run.dense_preparation
#print axioms PersistentPhylogeny.SpecGate.dense_preparation_rfl
#print axioms PersistentPhylogeny.Audit.dense_preparation_rfl
#print axioms PersistentPhylogeny.Audit.dense_preparation
#print axioms PersistentPhylogeny.Run.online_race
#print axioms PersistentPhylogeny.SpecGate.online_race_rfl
#print axioms PersistentPhylogeny.Audit.online_race_rfl
#print axioms PersistentPhylogeny.Audit.online_race
#print axioms PersistentPhylogeny.Run.whole_loop
#print axioms PersistentPhylogeny.SpecGate.whole_loop_rfl
#print axioms PersistentPhylogeny.Audit.whole_loop_rfl
#print axioms PersistentPhylogeny.Audit.whole_loop
#print axioms PersistentPhylogeny.Run.emission
#print axioms PersistentPhylogeny.SpecGate.emission_rfl
#print axioms PersistentPhylogeny.Audit.emission_rfl
#print axioms PersistentPhylogeny.Audit.emission
#print axioms PersistentPhylogeny.Run.whole_dense
#print axioms PersistentPhylogeny.SpecGate.whole_dense_rfl
#print axioms PersistentPhylogeny.Audit.whole_dense_rfl
#print axioms PersistentPhylogeny.Audit.whole_dense
#print axioms PersistentPhylogeny.Run.whole_interval
#print axioms PersistentPhylogeny.SpecGate.whole_interval_rfl
#print axioms PersistentPhylogeny.Audit.whole_interval_rfl
#print axioms PersistentPhylogeny.Audit.whole_interval
#print axioms PersistentPhylogeny.Run.checked_order
#print axioms PersistentPhylogeny.SpecGate.checked_order_rfl
#print axioms PersistentPhylogeny.Audit.checked_order_rfl
#print axioms PersistentPhylogeny.Audit.checked_order
#print axioms PersistentPhylogeny.Run.one_call_run
#print axioms PersistentPhylogeny.SpecGate.one_call_run_rfl
#print axioms PersistentPhylogeny.Audit.one_call_run_rfl
#print axioms PersistentPhylogeny.Audit.one_call_run
#print axioms PersistentPhylogeny.Expanded.expanded_active
#print axioms PersistentPhylogeny.SpecGate.expanded_active_rfl
#print axioms PersistentPhylogeny.Audit.expanded_active_rfl
#print axioms PersistentPhylogeny.Audit.expanded_active
#print axioms PersistentPhylogeny.Expanded.expanded_ordinary
#print axioms PersistentPhylogeny.SpecGate.expanded_ordinary_rfl
#print axioms PersistentPhylogeny.Audit.expanded_ordinary_rfl
#print axioms PersistentPhylogeny.Audit.expanded_ordinary
#print axioms PersistentPhylogeny.Expanded.full_inputs
#print axioms PersistentPhylogeny.SpecGate.full_inputs_rfl
#print axioms PersistentPhylogeny.Audit.full_inputs_rfl
#print axioms PersistentPhylogeny.Audit.full_inputs
#print axioms PersistentPhylogeny.Karp.graph_karp
#print axioms PersistentPhylogeny.SpecGate.graph_karp_rfl
#print axioms PersistentPhylogeny.Audit.graph_karp_rfl
#print axioms PersistentPhylogeny.Audit.graph_karp
#print axioms PersistentPhylogeny.Audit.verified_bundle
