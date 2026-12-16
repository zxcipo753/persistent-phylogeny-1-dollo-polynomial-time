module

public import PersistentPhylogeny.WordClosure
public import PersistentPhylogeny.Greedy

@[expose] public section

/-! Primitive-cost component growth and greedy removal. The column loop
reads all candidate flags, even when an earlier candidate would suffice.
A fresh row bank is filled for every simultaneous growth round. -/
namespace PersistentPhylogeny.WordMasks

open Hereditary UnitBudget

variable {n m : ℕ} {α β : Type}

lemma select_bound (f : α → Cost (Option β)) (k : ℕ) (h : ∀ x, (f x).2 ≤ k) (xs : List α) :
    (select f xs).2 ≤ scanCost xs.length k := by
  induction xs with
  | nil => simp [select,scanCost]
  | cons x xs ih =>
    change (select f xs).2+((f x).2+5) ≤ _
    exact (Nat.add_le_add ih (Nat.add_le_add_right (h x) 5)).trans
      (by simp only [scanCost,List.length_cons,Nat.succ_mul,Nat.add_assoc]; exact le_rfl)

def near (F : Rows m) (S : Fin m → Rows n) (W : Rows n) (x : Fin n) (i : Fin m) :
    Cost Bool :=
  let live := load F i
  let has := load (S i) x
  let e := meets (S i) W
  (live.1 && (has.1 && e.1),live.2+has.2+e.2+3)

def growBit (F : Rows m) (S : Fin m → Rows n) (W : Rows n) (x : Fin n) : Cost Bool :=
  let p := load W x
  let q := existsBit (near F S W x) (List.finRange m)
  (p.1 || q.1,p.2+q.2+1)

def bitCost (n m : ℕ) := 1+(2+m*((1+1+(2+n*7+1)+3)+4)+1)+1

lemma grow_bit_spec (F : Rows m) (S : Fin m → Rows n) (W : Rows n) (x : Fin n) :
    ((growBit F S W x).1 = true ↔ x ∈ growStep (F.image S) W) ∧
    (growBit F S W x).2 = bitCost n m := by
  obtain ⟨hv,hc⟩ := exists_spec (near F S W x) (1+1+(2+n*7+1)+3)
    (fun i => by simp only [near,load,meets_eq]) (List.finRange m)
  rw [List.length_finRange] at hc
  constructor
  · simp only [growBit,Bool.or_eq_true,hv,near,load,meets_eq,Bool.and_eq_true,
      decide_eq_true_eq,List.mem_finRange,true_and,growStep,Finset.mem_union]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨i,hi,hx,hm⟩
      exact Finset.mem_biUnion.mpr ⟨S i,Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i,hi,rfl⟩,hm⟩,hx⟩
    · intro h
      obtain ⟨s,hs,hx⟩ := Finset.mem_biUnion.mp h
      obtain ⟨he,hm⟩ := Finset.mem_filter.mp hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact ⟨i,hi,hx,hm⟩
  · simp only [growBit,load,hc,bitCost]

def expandRows (F : Rows m) (S : Fin m → Rows n) (W : Rows n) :=
  tab (growBit F S W) (List.finRange n)

def expandCost (n m : ℕ) := 2+n*(bitCost n m+4)

lemma expand_eq (F : Rows m) (S : Fin m → Rows n) (W : Rows n) :
    expandRows F S W = (growStep (F.image S) W,expandCost n m) := by
  have h := grow_bit_spec F S W
  obtain ⟨hv,hc⟩ := tab_spec (growBit F S W) _ (fun x => (h x).2) (List.finRange n)
  rw [List.length_finRange] at hc
  refine Prod.ext ?_ hc
  ext x
  exact (hv x).trans ((and_iff_right (List.mem_finRange _)).trans (h x).1)

def grow (F : Rows m) (S : Fin m → Rows n) : ℕ → Rows n → Cost (Rows n)
  | 0, W => (W,1)
  | k+1, W =>
    let a := expandRows F S W
    let r := grow F S k a.1
    (r.1,r.2+(a.2+2))

lemma fixed (E : Family n) (W : Rows n) (h : growStep E W = W) (k : ℕ) :
    growLoop E k W = W := by
  cases k with
  | zero => rfl
  | succ k => simp [growLoop,h]

lemma grow_eq (F : Rows m) (S : Fin m → Rows n) (k : ℕ) (W : Rows n) :
    grow F S k W = (growLoop (F.image S) k W,1+k*(expandCost n m+2)) := by
  induction k generalizing W with
  | zero => simp [grow,growLoop]
  | succ k ih =>
    simp only [grow,expand_eq,ih,Nat.succ_mul,Nat.add_assoc]
    rw [growLoop]
    split
    next h => rw [h,fixed _ _ h]
    next => rfl

def trial (F : Rows m) (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (i : Fin m) :
    Cost (Option (Fin m)) :=
  let a := load F i
  let c := size (S i)
  let w := grow F S (n+1) (S i)
  let d := diff w.1 (S i)
  let h := allowed g b i d.1
  let z := write F i false
  let u := check z.1 S g b w.1 d.1
  (if a.1 && (decide (c.1 = 0) || (h.1 && u.1)) then some i else none,
   a.2+c.2+w.2+d.2+h.2+z.2+u.2+9)

def trialCost (n m : ℕ) :=
  1+(2+n*5)+(1+(n+1)*(expandCost n m+2))+(2+n*8)+capCost n m+1+checkCost n m+9

lemma trial_spec (F : Rows m) (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (i : Fin m) :
    (trial F S g b i).1 =
      (if i ∈ F then if Greedy.test F S (cap n g b) i then some i else none else none) ∧
    (trial F S g b i).2 ≤ trialCost n m := by
  let W := Greedy.region F S i
  have hw : grow F S (n+1) (S i) = (W,1+(n+1)*(expandCost n m+2)) := grow_eq _ _ _ _
  obtain ⟨hv,hc⟩ := mask_closure (F.erase i) S g b W (W \ S i)
  simp only [trial,load,size_eq,hw,diff_eq,allowed_eq,write,Bool.false_eq_true,↓reduceIte,hv]
  constructor
  · by_cases he : i ∈ F
    · by_cases hs : S i = ∅
      · simp [he,hs,Greedy.test]
      · simp [he,Greedy.test,hs,Finset.card_eq_zero,W]
    · simp [he]
  · exact Nat.add_le_add_right (Nat.add_le_add_left hc _) _

lemma pick_spec (F : Rows m) (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (xs : List (Fin m)) :
    (select (trial F S g b) xs).1 = (Greedy.first F S (cap n g b) xs).1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases hi : i ∈ F <;> by_cases he : Greedy.test F S (cap n g b) i = true <;>
      simp [select,(trial_spec F S g b i).1,ih,Greedy.first,hi,he]

def greedy (S : Fin m → Rows n) (g : Graph m) (b : ℕ) : ℕ → Rows m → Cost Bool
  | 0, _ => (false,1)
  | k+1, F =>
    let h := size F
    let t := select (trial F S g b) (List.finRange m)
    match t.1 with
    | none => (decide (h.1 = 0),h.2+t.2+4)
    | some i =>
      let z := write F i false
      let r := greedy S g b k z.1
      (r.1,h.2+t.2+z.2+r.2+4)

def passCost (n m : ℕ) := (2+m*5)+scanCost m (trialCost n m)+5

lemma greedy_spec (S : Fin m → Rows n) (g : Graph m) (b k : ℕ) (F : Rows m) :
    (greedy S g b k F).1 = (Greedy.loop k S (cap n g b) F).1 ∧
    (greedy S g b k F).2 ≤ 1+k*passCost n m := by
  induction k generalizing F with
  | zero => exact ⟨rfl,by simp [greedy]⟩
  | succ k ih =>
    have hc := select_bound (trial F S g b) (trialCost n m)
      (fun x => (trial_spec F S g b x).2) (List.finRange m)
    rw [List.length_finRange] at hc
    have hp := pick_spec F S g b (List.finRange m)
    change (greedy S g b (k+1) F).1 =
      (Greedy.step S (cap n g b) (Greedy.loop k S (cap n g b)) F).1 ∧ _
    rw [greedy,size_eq]
    dsimp only
    unfold Greedy.step
    dsimp only
    rw [← hp,Nat.succ_mul]
    unfold passCost
    cases ht : (select (trial F S g b) (List.finRange m)).1 with
    | none =>
      constructor
      · by_cases he : F = ∅ <;> simp [he,Finset.card_eq_zero]
      · change 2+m*5 + (select (trial F S g b) (List.finRange m)).2+4 ≤ _
        omega
    | some i =>
      have hi := (Greedy.first_spec F S (cap n g b) (List.finRange m)).2.1 i (hp.symm.trans ht)
      have hn : F ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨i,hi.1⟩
      obtain ⟨hv,hw⟩ := ih (F.erase i)
      unfold passCost at hw
      simp only [hn,write,Bool.false_eq_true,↓reduceIte,hv]
      exact ⟨trivial,by omega⟩

def initial (m : ℕ) := tab (fun _ => (true,1)) (List.finRange m)

lemma initial_eq (m : ℕ) : initial m = (Finset.univ,2+m*5) := by
  obtain ⟨hv,hc⟩ := tab_spec (fun _ : Fin m => (true,1)) 1 (fun _ => rfl) (List.finRange m)
  rw [List.length_finRange] at hc
  refine Prod.ext ?_ hc
  ext x
  exact (hv x).trans (iff_of_true ⟨List.mem_finRange _,rfl⟩ (Finset.mem_univ _))

def decideCaps (S : Fin m → Rows n) (g : Graph m) (b : ℕ) : Cost Bool :=
  let a := initial m
  let r := greedy S g b (m+1) a.1
  (r.1,a.2+r.2)

def capsCost (n m : ℕ) := (2+m*5)+(1+(m+1)*passCost n m)

theorem mask_greedy (S : Fin m → Rows n) (g : Graph m) (b : ℕ) :
    ((decideCaps S g b).1 = true ↔ Feasible Finset.univ S ∅ (cap n g b)) ∧
    (decideCaps S g b).2 ≤ capsCost n m := by
  obtain ⟨hv,hc⟩ := greedy_spec S g b (m+1) Finset.univ
  rw [decideCaps,initial_eq]
  dsimp only
  rw [hv]
  exact ⟨(Greedy.recognize_caps S _ (cap_down n g b)).1,Nat.add_le_add_left hc _⟩

end PersistentPhylogeny.WordMasks
