module

public import PersistentPhylogeny.UnitBudget
public import PersistentPhylogeny.Certificates

@[expose] public section

/-! Word operations for the small-budget algorithm. A mask is a bank of
one-bit cells indexed by Fin n. The finite set is the denotation of this
bank. Only load and write access it. In particular no test of equality,
cardinality, disjointness, membership of a whole vector in a table or
union of masks is a single machine operation. Loop bookkeeping includes
initialization, guards, index fetches and increments. -/
namespace PersistentPhylogeny.WordMasks

open Hereditary UnitBudget

variable {m n : ℕ} {α β : Type}

abbrev Cost (α : Type) := α × ℕ

def load (a : Rows n) (x : Fin n) : Cost Bool := (decide (x ∈ a),1)
def write (a : Rows n) (x : Fin n) (b : Bool) : Cost (Rows n) :=
  (if b then insert x a else a.erase x,1)

theorem addressed_bit (a : Rows n) (x y : Fin n) (b : Bool) :
    load (write a x b).1 y = (if y = x then b else (load a y).1,1) ∧ (write a x b).2 = 1 := by
  cases b <;> by_cases h : y = x <;> simp [write,load,h]

def tab (f : Fin n → Cost Bool) : List (Fin n) → Cost (Rows n)
  | [] => (∅,2)
  | x :: xs =>
    let r := tab f xs
    let b := f x
    let a := write r.1 x b.1
    (a.1,r.2+(b.2+a.2+3))

lemma tab_spec (f : Fin n → Cost Bool) (k : ℕ) (h : ∀ x, (f x).2 = k) (xs : List (Fin n)) :
    (∀ y, y ∈ (tab f xs).1 ↔ y ∈ xs ∧ (f y).1 = true) ∧
    (tab f xs).2 = 2 + xs.length*(k+4) := by
  induction xs with
  | nil => simp [tab]
  | cons x xs ih =>
    refine ⟨?_,?_⟩
    · intro y
      by_cases he : y = x
      · subst y
        cases hb : (f x).1 <;> simp [tab,write,hb]
      · cases hb : (f x).1 <;> simp [tab,write,hb,he,ih.1]
    · simp only [tab,write,h,ih.2,List.length_cons,Nat.succ_mul,Nat.add_assoc]

def tally (f : α → Cost Bool) : List α → Cost ℕ
  | [] => (0,2)
  | x :: xs =>
    let b := f x
    let r := tally f xs
    (if b.1 then r.1+1 else r.1,r.2+(b.2+4))

lemma tally_spec (f : α → Cost Bool) (k : ℕ) (h : ∀ x, (f x).2 = k) (xs : List α) :
    (tally f xs).1 = (xs.filter (fun x => (f x).1)).length ∧
    (tally f xs).2 = 2 + xs.length*(k+4) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    cases hb : (f x).1 <;> simp [tally,hb,ih.1,ih.2,h,Nat.succ_mul,Nat.add_assoc]

/-- Scan the entire input, remembering the first hit. The found value is
a word or a fixed number of pointers to already materialized vectors. -/
def select (f : α → Cost (Option β)) : List α → Cost (Option β)
  | [] => (none,2)
  | x :: xs =>
    let v := f x
    let t := select f xs
    ((match v.1 with | none => t.1 | some z => some z),t.2+(v.2+5))

def scanCost (l k : ℕ) := 2 + l*(k+5)

lemma select_cost (f : α → Cost (Option β)) (k : ℕ) (h : ∀ x, (f x).2 = k) (xs : List α) :
    (select f xs).2 = scanCost xs.length k := by
  induction xs with
  | nil => simp [select,scanCost]
  | cons x xs ih =>
    simp only [select,h,ih,List.length_cons,scanCost,Nat.succ_mul,Nat.add_assoc]

lemma select_none (f : α → Cost (Option β)) (xs : List α) :
    (select f xs).1 = none ↔ ∀ i ∈ xs, (f i).1 = none := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    cases he : (f x).1 <;> simp [select,he,ih]

lemma select_some (f : α → Cost (Option β)) (xs : List α) (z : β)
    (h : (select f xs).1 = some z) : ∃ i ∈ xs, (f i).1 = some z := by
  induction xs with
  | nil => simp [select] at h
  | cons x xs ih =>
    rw [select] at h
    cases he : (f x).1 with
    | none =>
      simp only [he] at h
      obtain ⟨i,hi,he'⟩ := ih h
      exact ⟨i,List.mem_cons_of_mem _ hi,he'⟩
    | some a =>
      simp only [he] at h
      exact ⟨x,List.mem_cons_self,he.trans h⟩

def existsBit (f : α → Cost Bool) (xs : List α) : Cost Bool :=
  let t := tally f xs
  (decide (0 < t.1),t.2+1)

lemma exists_spec (f : α → Cost Bool) (k : ℕ) (h : ∀ x, (f x).2 = k) (xs : List α) :
    ((existsBit f xs).1 = true ↔ ∃ i ∈ xs, (f i).1 = true) ∧
    (existsBit f xs).2 = 2 + xs.length*(k+4)+1 := by
  obtain ⟨hv,hc⟩ := tally_spec f k h xs
  refine ⟨?_,congrArg Nat.succ hc⟩
  simp only [existsBit,hv,decide_eq_true_eq]
  constructor
  · intro hpos
    cases he : xs.filter (fun i => (f i).1) with
    | nil => rw [he] at hpos; exact (Nat.lt_irrefl 0 hpos).elim
    | cons x l =>
      have hx : x ∈ xs.filter (fun i => (f i).1) := he.symm ▸ List.mem_cons_self
      exact ⟨x,List.mem_filter.mp hx⟩
  · rintro ⟨x,hx,hb⟩
    have hm : x ∈ xs.filter (fun i => (f i).1) := List.mem_filter.mpr ⟨hx,hb⟩
    cases he : xs.filter (fun i => (f i).1) with
    | nil => rw [he] at hm; exact (List.not_mem_nil hm).elim
    | cons => exact Nat.succ_pos _

def unionBit (a b : Rows n) (x : Fin n) : Cost Bool :=
  let p := load a x
  let q := load b x
  (p.1 || q.1,p.2+q.2+1)

def diffBit (a b : Rows n) (x : Fin n) : Cost Bool :=
  let p := load a x
  let q := load b x
  (p.1 && !q.1,p.2+q.2+2)

def meetBit (a b : Rows n) (x : Fin n) : Cost Bool :=
  let p := load a x
  let q := load b x
  (p.1 && q.1,p.2+q.2+1)

def join (a b : Rows n) := tab (unionBit a b) (List.finRange n)
def diff (a b : Rows n) := tab (diffBit a b) (List.finRange n)
def meets (a b : Rows n) := existsBit (meetBit a b) (List.finRange n)
def extra (a b : Rows n) := existsBit (diffBit a b) (List.finRange n)
def size (a : Rows n) := tally (load a) (List.finRange n)

lemma join_eq (a b : Rows n) : join a b = (a ∪ b,2+n*7) := by
  obtain ⟨hv,hc⟩ := tab_spec (unionBit a b) 3 (fun _ => rfl) (List.finRange n)
  refine Prod.ext ?_ (by rw [List.length_finRange] at hc; exact hc)
  ext x
  simp only [join,hv,unionBit,load,List.mem_finRange,true_and,Bool.or_eq_true,
    decide_eq_true_eq,Finset.mem_union]

lemma diff_eq (a b : Rows n) : diff a b = (a \ b,2+n*8) := by
  obtain ⟨hv,hc⟩ := tab_spec (diffBit a b) 4 (fun _ => rfl) (List.finRange n)
  refine Prod.ext ?_ (by rw [List.length_finRange] at hc; exact hc)
  ext x
  simp [diff,hv,diffBit,load]

lemma meets_eq (a b : Rows n) : meets a b = (decide (a ∩ b).Nonempty,2+n*7+1) := by
  obtain ⟨hv,hc⟩ := exists_spec (meetBit a b) 3 (fun _ => rfl) (List.finRange n)
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) (by rw [List.length_finRange] at hc; exact hc)
  simp only [meets,hv,meetBit,load,List.mem_finRange,true_and,Bool.and_eq_true,
    decide_eq_true_eq,Finset.Nonempty,Finset.mem_inter]

lemma extra_eq (a b : Rows n) : extra a b = (decide (a \ b).Nonempty,2+n*8+1) := by
  obtain ⟨hv,hc⟩ := exists_spec (diffBit a b) 4 (fun _ => rfl) (List.finRange n)
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) (by rw [List.length_finRange] at hc; exact hc)
  simp [extra,hv,diffBit,load,Finset.Nonempty]

lemma size_eq (a : Rows n) : size a = (a.card,2+n*5) := by
  obtain ⟨hv,hc⟩ := tally_spec (load a) 1 (fun _ => rfl) (List.finRange n)
  refine Prod.ext ?_ (by rw [List.length_finRange] at hc; exact hc)
  have he : ((List.finRange n).filter (fun x => (load a x).1)).toFinset = a := by
    ext x
    simp [load]
  rw [size,hv,← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),he]

def crosses (a b : Rows n) : Cost Bool :=
  let x := meets a b
  let y := extra a b
  let z := extra b a
  (x.1 && (y.1 && z.1),x.2+y.2+z.2+2)

def crossCost (n : ℕ) := (2+n*7+1)+(2+n*8+1)+(2+n*8+1)+2

lemma crosses_eq (a b : Rows n) : crosses a b = (decide (Crosses a b),crossCost n) := by
  rw [crosses,meets_eq,extra_eq,extra_eq]
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  simp only [Bool.and_eq_true,decide_eq_true_eq,Crosses]

def incident (g : Graph m) (i j : Fin m) : Cost Bool := (g i j || g j i,3)

def allowed (g : Graph m) (b : ℕ) (i : Fin m) (d : Rows n) : Cost Bool :=
  let e := existsBit (incident g i) (List.finRange m)
  let s := size d
  (!e.1 || decide (s.1 ≤ b),e.2+s.2+3)

def capCost (n m : ℕ) := (2+m*7+1)+(2+n*5)+3

lemma allowed_eq (g : Graph m) (b : ℕ) (i : Fin m) (d : Rows n) :
    allowed g b i d = (cap n g b i d,capCost n m) := by
  obtain ⟨he,hc⟩ := exists_spec (incident g i) 3 (fun _ => rfl) (List.finRange m)
  rw [allowed,size_eq]
  rw [List.length_finRange] at hc
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) (by dsimp only; rw [hc]; rfl)
  have h : ∀ x : Bool, (!x) = true ↔ ¬ x = true := by intro x; cases x <;> decide
  simp only [Bool.or_eq_true,h,he,incident,cap,decide_eq_true_eq,List.mem_finRange,true_and]
  by_cases hp : ∃ i_1, g i i_1 = true ∨ g i_1 i = true <;> simp [hp]

end PersistentPhylogeny.WordMasks
