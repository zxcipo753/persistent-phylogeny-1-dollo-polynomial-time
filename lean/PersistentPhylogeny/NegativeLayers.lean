module

public import PersistentPhylogeny.PackedSearch
public import PersistentPhylogeny.Decision

@[expose] public section

/-! The negative family has the four-cycle as its first four columns.
Each appended triple is read from the dense input. All rows of a triple
can be recovered from its eight representative positions. -/
namespace PersistentPhylogeny.Search

open Hereditary Counterexamples Blocks

variable {k : ℕ}

abbrev CycleMatrix (k : ℕ) := Fin (4+4*k) → Fin (4+3*k) → Bool

def firstRow (k : ℕ) (x : Fin 4) : Fin (4+4*k) := ⟨x.val,by omega⟩
def firstCol (k : ℕ) (x : Fin 4) : Fin (4+3*k) := ⟨x.val,by omega⟩

def cycleColumns (k : ℕ) (i : Fin (4+3*k)) : Rows (4+4*k) :=
  if h : i.val < 4 then (H0Supports ⟨i.val,h⟩).image (firstRow k) else
    Finset.univ.filter (fun r => pattern ((i.val-4)/3) ((i.val-4)%3) r.val)

def cycleData (k : ℕ) : CycleMatrix k := matrixOfSupports (cycleColumns k)

lemma cycle_first (k : ℕ) :
    (fun i => pull (firstRow k) (cycleColumns k (firstCol k i))) = H0Supports := by
  funext i
  ext x
  have hlt : (firstCol k i).val < 4 := i.isLt
  simp only [mem_pull, cycleColumns, hlt, ↓reduceDIte]
  have hi' : (⟨(firstCol k i).val, hlt⟩ : Fin 4) = i := Fin.ext rfl
  rw [hi']
  have hi : Function.Injective (firstRow k) := fun _ _ e => Fin.ext (congrArg (Fin.val : Fin (4+4*k) → ℕ) e)
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp hx
    exact hi hxy ▸ hy
  · exact fun hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩

theorem cycle_impossible (k : ℕ) :
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (cycleData k) := by
  intro h
  obtain ⟨B,hB⟩ := (valid_tree (cycleColumns k)).mp h
  have hp := hB.pullback (firstRow k) (firstCol k)
  rw [cycle_first] at hp
  exact infeasible_H0 ((valid_tree _).mpr ⟨_,hp⟩)

def cycleLayer (M : CycleMatrix k) (j : Fin k) (a : Fin 3) (r : Fin 8) : Bool :=
  M ⟨view j.val r.val,by unfold view; split <;> omega⟩
    ⟨4+3*j.val+a.val,by omega⟩

lemma cycle_cells (j : Fin k) (a : Fin 3) (r : Fin (4+4*k)) :
    cycleData k r ⟨4+3*j.val+a.val,by omega⟩ = true ↔ pattern j.val a.val r.val := by
  have hn : ¬ 4+3*j.val+a.val < 4 := by omega
  have he : (4+3*j.val+a.val-4)/3 = j.val := by omega
  have hr : (4+3*j.val+a.val-4)%3 = a.val := by omega
  simp only [cycleData,matrixOfSupports,decide_eq_true_eq,cycleColumns,hn,↓reduceDIte,
    Finset.mem_filter,Finset.mem_univ,true_and,he,hr]

lemma cycle_projection (j : Fin k) (a : Fin 3) :
    cycleLayer (cycleData k) j a = fun x => decide (pattern 0 a.val x.val) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [cycleLayer,cycle_cells,decide_eq_true_eq]
  simp only [pattern,view]
  split <;> omega

def localIndex (j r : ℕ) : Fin 8 :=
  ⟨if r < 4 then r else if r < 4+4*j then 3 else min 7 (r-4*j),by split_ifs <;> omega⟩

def decode (bits : Fin 8 → Bool) (j r : ℕ) : Bool :=
  decide (r < 8+4*j) && bits (localIndex j r)

lemma decode_pattern (j a r : ℕ) :
    decode (fun x => decide (pattern 0 a x.val)) j r = true ↔ pattern j a r := by
  simp only [decode,Bool.and_eq_true,decide_eq_true_eq,localIndex,pattern,Nat.min_def]
  split_ifs <;> omega

theorem decode_layers (j : Fin k) (a : Fin 3) :
    (∀ r : Fin (4+4*k), decode (cycleLayer (cycleData k) j a) j.val r.val =
      cycleData k r ⟨4+3*j.val+a.val,by omega⟩) ∧
    (∀ r : Fin (5+4*k), decode (project (data k) j a) j.val r.val =
      data k r ⟨3+3*j.val+a.val,by omega⟩) := by
  constructor
  · intro r
    rw [cycle_projection,Bool.eq_iff_iff,decode_pattern,cycle_cells]
  · intro r
    rw [projection_eq,Bool.eq_iff_iff,decode_pattern,layer_cells]

def cycleBase (M : CycleMatrix k) (i x : Fin 4) : Bool := M (firstRow k x) (firstCol k i)

def cycleSeed (M : CycleMatrix k) : Graph :=
  plain [mask (cycleBase M 0),mask (cycleBase M 1),mask (cycleBase M 2),mask (cycleBase M 3)]

def cycleFrame (M : CycleMatrix k) (j : Fin k) : Graph :=
  ⟨[mask (cycleLayer M j 0),mask (cycleLayer M j 1),mask (cycleLayer M j 2)],[],15⟩

def cycleStack (M : CycleMatrix k) : State :=
  (List.finRange k).reverse.map (cycleFrame M) ++ [cycleSeed M]

def cycleSearch (M : CycleMatrix k) : Answer := visit (2*k+1) (cycleStack M)

lemma seed_bits (k : ℕ) (i : Fin 4) :
    cycleBase (cycleData k) i = fun x => decide (x ∈ H0Supports i) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [cycleBase,cycleData,matrixOfSupports,decide_eq_true_eq,decide_eq_true_eq]
  have he : pull (firstRow k) (cycleColumns k (firstCol k i)) = H0Supports i :=
    congrFun (cycle_first k) i
  rw [← he,mem_pull]

lemma cycle_read (k : ℕ) : cycleStack (cycleData k) = nest false k := by
  have hs : cycleSeed (cycleData k) = seed false := by
    unfold cycleSeed
    rw [seed_bits,seed_bits,seed_bits,seed_bits]
    decide
  have hf : cycleFrame (cycleData k) = fun _ => layer false := by
    funext j
    unfold cycleFrame
    rw [cycle_projection,cycle_projection,cycle_projection]
    decide
  simp only [cycleStack,hf,hs,List.map_const',List.length_reverse,List.length_finRange,nest]

theorem cycle_calls (k : ℕ) :
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (cycleData k) ∧
    cycleSearch (cycleData k) = (false,3*2^k-2) ∧ 2^k ≤ (cycleSearch (cycleData k)).2 := by
  have he : cycleSearch (cycleData k) = (false,3*2^k-2) := by
    rw [cycleSearch,cycle_read]
    exact visits false k _ (by omega)
  refine ⟨cycle_impossible k,he,?_⟩
  rw [he]
  have hp : 1 ≤ 2^k := Nat.one_le_two_pow
  change 2^k ≤ 3*2^k-2
  omega

theorem cycle_recurrence (k : ℕ) :
    (cycleSearch (cycleData 0)).2 = 1 ∧
    (cycleSearch (cycleData (k+1))).2 = 2*(cycleSearch (cycleData k)).2 + 2 := by
  rw [(cycle_calls 0).2.1,(cycle_calls (k+1)).2.1,(cycle_calls k).2.1,Nat.pow_succ]
  have hp : 1 ≤ 2^k := Nat.one_le_two_pow
  constructor
  · rfl
  · change 3*(2^k*2)-2 = 2*(3*2^k-2)+2
    omega

end PersistentPhylogeny.Search
