module

public import PersistentPhylogeny.FullCounts

@[expose] public section

namespace PersistentPhylogeny.Expanded

open Counterexamples
open scoped Classical

def read : Columns → ℕ → Mask
  | [], _ => ∅
  | A::_, 0 => A
  | _::l, i+1 => read l i

def Reads {n m : ℕ} (g : Full) (M : Fin n → Fin m → Bool) :=
  g.width = n ∧ g.black.length = m ∧ g.red = [] ∧
    ∀ x i, M x i = true ↔ x.val ∈ read g.black i.val

lemma left_read (l r : Columns) (i : ℕ) (h : i < l.length) :
    read (l++r) i = read l i := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ (Nat.lt_of_succ_lt_succ h)

lemma right_read (l r : Columns) (i : ℕ) :
    read (l++r) (l.length+i) = read r i := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.length_cons,Nat.succ_add,List.cons_append,read,ih]

lemma size (r : Bool) (k : ℕ) : (bank r k).length = (base r).length+3*k := by
  induction k with
  | zero => simp [bank]
  | succ k ih => simp only [bank,List.length_append,ih,List.length_cons,List.length_nil,Nat.mul_succ,Nat.add_assoc]

lemma seed_read (r : Bool) (k i : ℕ) (hi : i < (base r).length) :
    read (bank r k) i = read (base r) i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bank,left_read _ _ _ (by rw [size]; omega),ih]

lemma frame_read (r : Bool) (k j a i : ℕ) (hj : j < k) (ha : a < 3) :
    i ∈ read (bank r k) ((base r).length+3*j+a) ↔ Search.pattern j a i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bank]
    by_cases e : j = k
    · subst j
      rw [← size r k,right_read]
      have eq : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases eq with rfl | rfl | rfl <;>
        simp [read,X,Y,Z,pair,below,width,Search.pattern] <;> omega
    · rw [left_read _ _ _ (by rw [size]; omega)]
      exact ih (by omega)

lemma h0_bit (i : Fin 4) (x : ℕ) :
    (∃ z ∈ H0Supports i, z.val = x) ↔ x ∈ read (base false) i.val := by
  fin_cases i <;> simp [H0Supports,base,read,pair] <;> omega

lemma cycle_reads (k : ℕ) : Reads (F k) (Search.cycleData k) := by
  refine ⟨rfl,size false k,rfl,?_⟩
  intro x i
  by_cases hi : i.val < 4
  · change Search.cycleData k x i = true ↔ x.val ∈ read (bank false k) i.val
    rw [seed_read false k _ hi]
    simp only [Search.cycleData,matrixOfSupports,decide_eq_true_eq,Search.cycleColumns,
      hi,↓reduceDIte,Finset.mem_image]
    refine Iff.trans ?_ (h0_bit ⟨i.val,hi⟩ x.val)
    exact ⟨fun ⟨z,hz,e⟩ => ⟨z,hz,congrArg Fin.val e⟩,
      fun ⟨z,hz,e⟩ => ⟨z,hz,Fin.ext e⟩⟩
  · let j : Fin k := ⟨(i.val-4)/3,by omega⟩
    let a : Fin 3 := ⟨(i.val-4)%3,by omega⟩
    have e : i = ⟨4+3*j.val+a.val,by omega⟩ := by
      apply Fin.ext
      change i.val = 4+3*((i.val-4)/3)+(i.val-4)%3
      omega
    rw [e,Search.cycle_cells]
    exact (frame_read false k j.val a.val x.val j.isLt a.isLt).symm

lemma cap_reads (k : ℕ) : Reads (K k) (Search.data k) := by
  have hl : (bank true k).length = 3+3*k := size true k
  refine ⟨by change 4+4*k+1 = _; omega,?_,rfl,?_⟩
  · rw [K,List.length_append,hl,List.length_cons,List.length_cons,List.length_nil]
    omega
  intro x i
  change Search.data k x i = true ↔
    x.val ∈ read (bank true k++[star (width k),below (width k)]) i.val
  by_cases h : i.val < 3+3*k
  · rw [left_read _ _ _ (by omega)]
    by_cases hi : i.val < 3
    · rw [seed_read true k _ hi]
      have e : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      simp only [Search.data,matrixOfSupports,KkSupports,decide_eq_true_eq]
      rcases e with e | e | e <;> simp [e,base,read,pair]
    · let j : Fin k := ⟨(i.val-3)/3,by omega⟩
      let a : Fin 3 := ⟨(i.val-3)%3,by omega⟩
      have e : i = ⟨3+3*j.val+a.val,by omega⟩ := by
        apply Fin.ext
        change i.val = 3+3*((i.val-3)/3)+(i.val-3)%3
        omega
      rw [e,Search.layer_cells]
      exact (frame_read true k j.val a.val x.val j.isLt a.isLt).symm
  · have h₀ : i.val ≠ 0 := by omega
    have h₁ : i.val ≠ 1 := by omega
    have h₂ : i.val ≠ 2 := by omega
    have eq : i.val = (bank true k).length+0 ∨ i.val = (bank true k).length+1 := by omega
    simp only [Search.data,matrixOfSupports,KkSupports,decide_eq_true_eq,h₀,h₁,h₂,h,
      ↓reduceIte]
    split
    next he =>
      simp only [tailSet,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [eq.resolve_right (by omega),right_read,read]
      change (_ ≤ x.val) ↔ 3 ≤ x.val ∧ x.val ≤ 4+4*k
      omega
    next he =>
      simp only [prefSet,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [eq.resolve_left (by omega),right_read,read,read]
      change x.val < 5+4*k-1 ↔ x.val < 4+4*k
      omega

theorem full_inputs (k : ℕ) :
    Reads (F k) (Search.cycleData k) ∧ Reads (K k) (Search.data k) ∧
    Fails true (F k) (3*2^k-2) ∧
    ∃ n, 2^k ≤ n ∧ FailedTrial false (K k) (star (width k)) n :=
  ⟨cycle_reads k,cap_reads k,(expanded_active k).2.2.1,ordinaryCalls k,
    (expanded_ordinary k).2.2.1,(expanded_ordinary k).2.1⟩

end PersistentPhylogeny.Expanded
