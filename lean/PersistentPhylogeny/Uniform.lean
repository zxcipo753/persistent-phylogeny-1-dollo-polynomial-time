module

public import PersistentPhylogeny.OracleTree
public import PersistentPhylogeny.Minimize
public import PersistentPhylogeny.Direct

@[expose] public section

/-! Deterministic query program. Hereditary rules are only consulted
by the run interpreter. Tree recovery sees the positive transcript. -/
namespace PersistentPhylogeny.Uniform

open Hereditary Decision

variable {n m : ℕ} {A : Fin m → Bool} {M : Fin n → Fin m → Bool}

def Meets (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) (t : Program m n) : Prop :=
  ∀ L, Downward F L → CorrectOn F S Q L t ∧ (exec L t).1.length ≤ 4 * F.card

def synthesize (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) : Program m n :=
  Direct.program F S Q

theorem synthesis (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) :
    Meets F S Q (synthesize F S Q) := by
  intro L hd
  obtain ⟨ha,hb,hc⟩ := Direct.direct_solver F S Q L hd
  exact ⟨⟨ha,hb⟩,hc.trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4))⟩

/-- Recovery uses only the query answers recorded on the path. -/
def emitTree (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (ys : List (Query m n)) (v : Bool) :
    Option (CompactTree n m A) :=
  if v then (Minimize.build A M (known ys)).1 else none

lemma emit_spec (ys : List (Query m n)) (v : Bool)
    (he : v = true → Feasible (inactive A) (support M) (activeZeroSets A M) (known ys)) :
    ((emitTree A M ys v).isSome ↔ v = true) ∧
      ∀ T, emitTree A M ys v = some T → Output M (known ys) T := by
  cases v with
  | false => simp [emitTree]
  | true =>
    have hd := known_down (inactive A) ys
    obtain ⟨h,hv,_⟩ := Minimize.build_spec A M (known ys) hd
    have hy := h.mpr ((hereditary_pairs hd M).mpr (he rfl))
    exact ⟨iff_of_true hy rfl,hv⟩

def seeds (A : Fin m → Bool) (M : Fin n → Fin m → Bool) :=
  ((List.finRange m).filter A).map (zeroSet M)

lemma seeds_spec (A : Fin m → Bool) (M : Fin n → Fin m → Bool) :
    (seeds A M).toFinset = activeZeroSets A M ∧ (seeds A M).length ≤ m := by
  constructor
  · ext d
    simp [seeds,activeZeroSets]
  · simpa only [seeds,List.length_map,List.length_finRange] using
      List.length_filter_le A (List.finRange m)

def matrixProgram (A : Fin m → Bool) (M : Fin n → Fin m → Bool) :=
  Direct.withList (inactive A) (support M) (seeds A M)

lemma matrix_spec (A : Fin m → Bool) (M : Fin n → Fin m → Bool) :
    Direct.Solves (inactive A) (support M) (activeZeroSets A M) (matrixProgram A M) := by
  rw [← (seeds_spec A M).1]
  exact Direct.withList_spec _ _ _

def algorithm (A : Fin m → Bool) (M : Fin n → Fin m → Bool) :
    Decision (Query m n) (Option (CompactTree n m A)) :=
  decorate (emitTree A M) (matrixProgram A M)

theorem uniform_reconstruction (A : Fin m → Bool) (M : Fin n → Fin m → Bool)
    (L : Rule (Fin m) n) (hd : Downward (inactive A) L) :
    let r := run (Function.uncurry L) (algorithm A M)
    r.1.length ≤ 4*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → T.numEdges ≤ 2*m ∧ ∃ h : T.Valid M, Respects (T.toGeneral h) L := by
  let t := matrixProgram A M
  have ht : Direct.Solves (inactive A) (support M) (activeZeroSets A M) t := matrix_spec A M
  obtain ⟨⟨hl,he⟩,hb⟩ := ht L hd
  let ys := (exec L t).1.filter (Function.uncurry L)
  have hs : exec L t = exec (known ys) t := same_trace hd hl
  have hgood := (ht (known ys) (known_down _ _)).1.2
  rw [← hs] at hgood
  obtain ⟨hy,ho⟩ := emit_spec (A := A) (M := M) ys (exec L t).2 hgood.mp
  have hc : (inactive A).card ≤ m := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (inactive A))
  dsimp only [algorithm]
  rw [decorate_run]
  refine ⟨hb.trans (Nat.mul_le_mul (by decide : 3 ≤ 4) hc),hl,hy.trans (he.trans (hereditary_pairs hd M).symm),?_⟩
  intro T hT
  obtain ⟨hn,hv,hr⟩ := ho T hT
  exact ⟨hn,hv,fun i hi v hv' => known_sub hd _ i hi _ (hr i hi v hv')⟩

theorem direct_reconstruction (A : Fin m → Bool) (M : Fin n → Fin m → Bool)
    (L : Rule (Fin m) n) (hd : Downward (inactive A) L) :
    let r := run (Function.uncurry L) (algorithm A M)
    r.1.length ≤ 3*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → T.numEdges ≤ 2*m ∧ ∃ h : T.Valid M, Respects (T.toGeneral h) L := by
  obtain ⟨_,ho⟩ := uniform_reconstruction A M L hd
  refine ⟨?_,ho⟩
  dsimp only [algorithm]
  rw [decorate_run]
  have hc : (inactive A).card ≤ m := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (inactive A))
  exact (matrix_spec A M L hd).2.trans
    (Nat.mul_le_mul_left _ hc)

end PersistentPhylogeny.Uniform
