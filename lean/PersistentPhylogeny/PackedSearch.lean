module

public import PersistentPhylogeny.Search

@[expose] public section

/-! Read the compressed stack from the columns of a dense input. The
first four rows retain the prescribed triple and a representative of
its complement. A layer adds the four positions in its own group. -/
namespace PersistentPhylogeny.Search

open Counterexamples

abbrev Dense (k : ℕ) := Fin (5+4*k) → Fin (5+3*k) → Bool

variable {k : ℕ}

def mask {w : ℕ} (f : Fin w → Bool) : ℕ :=
  (List.finRange w).foldr (fun x a => if f x then 2^x.val + a else a) 0

def baseBits (M : Dense k) (a : Fin 3) (r : Fin 4) : Bool :=
  M ⟨r.val,by omega⟩ ⟨a.val,by omega⟩

def view (j : ℕ) (r : ℕ) : ℕ := if r < 4 then r else r + 4*j

def project (M : Dense k) (j : Fin k) (a : Fin 3) (r : Fin 8) : Bool :=
  M ⟨view j.val r.val,by unfold view; split <;> omega⟩
    ⟨3 + 3*j.val + a.val,by omega⟩

def finalBits (M : Dense k) (a : Fin 2) (r : Fin 5) : Bool :=
  M ⟨view k r.val,by unfold view; split <;> omega⟩ ⟨3 + 3*k + a.val,by omega⟩

def readLayer (M : Dense k) (j : Fin k) : Graph :=
  ⟨[mask (project M j 0),mask (project M j 1),mask (project M j 2)],[7],15⟩

def readBase (M : Dense k) : Graph :=
  plain [mask (baseBits M 0),mask (baseBits M 1),mask (baseBits M 2)] [7]

def readCap (M : Dense k) : Graph := ⟨[mask (finalBits M 0),mask (finalBits M 1)],[],15⟩

def stack (M : Dense k) : State :=
  ((List.finRange k).reverse.map (readLayer M)) ++ [readBase M]

def matrixTrial (M : Dense k) (q : List ℕ) : Answer :=
  conjunction (visit (2*k+1)) ((parts (batch (readCap M) q)).map (enter (stack M)))

def data (k : ℕ) : Dense k := matrixOfSupports (KkSupports k)

def pattern (j a r : ℕ) : Prop :=
  (a = 0 ∧ r < 6+4*j) ∨
  (a = 1 ∧ (r = 5+4*j ∨ r = 6+4*j)) ∨
  (a = 2 ∧ (r = 6+4*j ∨ r = 7+4*j))

instance patternDec (j a r : ℕ) : Decidable (pattern j a r) := by
  unfold pattern
  infer_instance

/-- All original rows, including those not chosen as representatives. -/
theorem layer_cells (j : Fin k) (a : Fin 3) (r : Fin (5+4*k)) :
    data k r ⟨3+3*j.val+a.val,by omega⟩ = true ↔ pattern j.val a.val r.val := by
  have h0 : 3+3*j.val+a.val ≠ 0 := by omega
  have h1 : 3+3*j.val+a.val ≠ 1 := by omega
  have h2 : 3+3*j.val+a.val ≠ 2 := by omega
  have h3 : 3+3*j.val+a.val < 3+3*k := by omega
  have he : (3+3*j.val+a.val-3)/3 = j.val := by omega
  have hr : (3+3*j.val+a.val-3)%3 = a.val := by omega
  simp only [data,matrixOfSupports,decide_eq_true_eq,KkSupports,h0,h1,h2,h3,↓reduceIte,
    he,hr,pattern]
  split_ifs <;> simp only [prefSet,Finset.mem_filter,Finset.mem_univ,true_and] <;> omega

lemma projection_eq (j : Fin k) (a : Fin 3) :
    project (data k) j a = fun r => decide (pattern 0 a.val r.val) := by
  funext r
  apply Bool.eq_iff_iff.mpr
  rw [project,layer_cells,decide_eq_true_eq]
  simp only [pattern,view]
  split <;> omega

lemma base_eq (a : Fin 3) :
    baseBits (data k) a = fun r => decide
      ((a.val = 0 ∧ (r.val = 0 ∨ r.val = 1)) ∨
       (a.val = 1 ∧ (r.val = 0 ∨ r.val = 3)) ∨
       (a.val = 2 ∧ (r.val = 2 ∨ r.val = 3))) := by
  funext r
  apply Bool.eq_iff_iff.mpr
  fin_cases a <;> simp [baseBits,data,matrixOfSupports,KkSupports]

lemma cap_eq (a : Fin 2) :
    finalBits (data k) a = fun r => decide
      ((a.val = 0 ∧ 3 ≤ r.val) ∨ (a.val = 1 ∧ r.val < 4)) := by
  have h0 : 3+3*k+a.val ≠ 0 := by omega
  have h1 : 3+3*k+a.val ≠ 1 := by omega
  have h2 : 3+3*k+a.val ≠ 2 := by omega
  have h3 : ¬ 3+3*k+a.val < 3+3*k := by omega
  funext r
  apply Bool.eq_iff_iff.mpr
  simp only [finalBits,data,matrixOfSupports,decide_eq_true_eq,KkSupports,h0,h1,h2,h3,
    ↓reduceIte]
  split <;> simp only [tailSet,prefSet,Finset.mem_filter,Finset.mem_univ,true_and,view] <;>
    split <;> omega

theorem packed_input (k : ℕ) :
    readCap (data k) = cap ∧ stack (data k) = nest true k := by
  have h : readLayer (data k) = fun _ => layer true := by
    funext j
    unfold readLayer
    rw [projection_eq,projection_eq,projection_eq]
    decide
  have hb : readBase (data k) = seed true := by
    unfold readBase
    rw [base_eq,base_eq,base_eq]
    decide
  constructor
  · unfold readCap
    rw [cap_eq,cap_eq]
    decide
  · simp only [stack,h,hb,List.map_const',List.length_reverse,List.length_finRange,nest]

theorem matrix_calls (k : ℕ) :
    HasZeroRootPersistentTree (5+4*k) (5+3*k) (data k) ∧
    ∀ q ∈ ([[24],[24,15],[15,24]] : List (List ℕ)),
      matrixTrial (data k) q = (false,3*2^k-2) ∧ 2^k ≤ (matrixTrial (data k) q).2 := by
  refine ⟨Kk_feasible_all_k k,?_⟩
  intro q hq
  rw [matrixTrial,(packed_input k).1,(packed_input k).2]
  exact (positive_first_trial k).2 q hq

theorem matrix_recurrence (k : ℕ) :
    (matrixTrial (data (k+1)) [24]).2 = 2*(matrixTrial (data k) [24]).2 + 2 := by
  rw [((matrix_calls (k+1)).2 [24] (by simp)).1,((matrix_calls k).2 [24] (by simp)).1,
    Nat.pow_succ]
  have h : 1 ≤ 2^k := Nat.one_le_two_pow
  omega

end PersistentPhylogeny.Search
