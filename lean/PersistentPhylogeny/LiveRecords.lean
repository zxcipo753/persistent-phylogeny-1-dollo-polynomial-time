module

public import PersistentPhylogeny.RunLabels

@[expose] public section

/-! Cache updates for a supplied permutation. The selected container
gets one backward successor pass. Its children need not be intervals.
A missing row is found by at most three successor reads, and one
child-size read suffices to test a one-node complement. -/
namespace PersistentPhylogeny.Run

open Hereditary SparseGraph IntervalCrossing
open scoped Classical

variable {n m : ℕ} {S W d : Rows n} {u : Layout n} {z : Label}
  {M : Bank n m} {s : Store n m}

def marks (u : Layout n) (d : Rows n) (j : ℕ) :=
  if h : j < n then decide (u.order.symm ⟨j,h⟩ ∈ d) else false

lemma mark_at (u : Layout n) (d : Rows n) (x : Fin n) :
    marks u d (u.rank x) = true ↔ x ∈ d := by
  simp [marks,Layout.rank]

lemma reindex (u : Layout n) (P : Fin n → Prop) :
    (∃ x, P x) ↔ ∃ x, P (u.order x) :=
  ⟨fun ⟨x,h⟩ => ⟨u.order.symm x,by simpa using h⟩,fun ⟨x,h⟩ => ⟨_,h⟩⟩

/-- The same two prefix banks serve all records against d. -/
theorem record_flags (u : Layout n) (S d : Rows n) (z : Label)
    (hb : z.left.hi < n ∧ z.right.hi < n)
    (he : ∀ x, z.has (u.rank x) ↔ x ∈ S) :
    let p := RankTable.make (marks u d) n
    let q := RankTable.make (invert (marks u d)) n
    p.2+q.2 = 4+18*n ∧ (test p.1 q.1 n z).2 ≤ 63 ∧
    ((test p.1 q.1 n z).1 = true ↔ Crosses d S) ∧
    ((inside q.1 z).1 = false ↔ S ⊆ d) := by
  let R := marks u d
  have hrank : ∀ x, (u.order x).val = u.rank x := fun _ => rfl
  have a : (inside (RankTable.make R n).1 z).1 = true ↔ (d ∩ S).Nonempty := by
    rw [inside_eq R n z hb,reindex u]
    simp only [Finset.Nonempty,Finset.mem_inter,R,hrank,mark_at,he]
  have b : (outside (RankTable.make R n).1 n z).1 = true ↔ (d \ S).Nonempty := by
    rw [outside_eq R n z hb,reindex u]
    simp only [Finset.Nonempty,Finset.mem_sdiff,R,hrank,mark_at,he]
  have c : (inside (RankTable.make (invert R) n).1 z).1 = true ↔ (S \ d).Nonempty := by
    rw [inside_eq (invert R) n z hb,reindex u]
    have hv : ∀ x, invert R (u.rank x) = true ↔ x ∉ d := by
      intro x
      simp [invert,R,← mark_at u d x]
    simp only [hrank,hv,he,Finset.Nonempty,Finset.mem_sdiff]
    exact exists_congr fun _ => and_comm
  refine ⟨?_,?_,?_,?_⟩
  · rw [(RankTable.make_spec _ _).1,(RankTable.make_spec _ _).1]
    omega
  · change 55 ≤ 63
    decide
  · change (test (RankTable.make R n).1 (RankTable.make (invert R) n).1 n z).1 = true ↔ _
    simp only [test,both,Bool.and_eq_true,a,b,c,Crosses]
  · have neg : ∀ x : Bool, x = false ↔ ¬x = true := by intro x; cases x <;> decide
    rw [neg,c,Finset.not_nonempty_iff_eq_empty,Finset.sdiff_eq_empty_iff_subset]

/-- Cell n is the sentinel. Building the table for k positions writes
the keys n-k through n-1, in decreasing order. -/
def successors (R : ℕ → Bool) (n : ℕ) : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (fun _ => n,2)
  | k+1 =>
    let a := successors R n k
    let i := n-(k+1)
    let t := if R i then i else a.1 (i+1)
    (fun j => if j = i then t else a.1 j,a.2+9)

lemma successors_spec (R : ℕ → Bool) (n k : ℕ) (h : k ≤ n) :
    let a := successors R n k
    a.2 = 2+9*k ∧ ∀ j, n-k ≤ j → j ≤ n →
      j ≤ a.1 j ∧ (a.1 j < n → R (a.1 j) = true) ∧
      ∀ y, j ≤ y → y < n → R y = true → a.1 j ≤ y := by
  induction k with
  | zero =>
    refine ⟨rfl,?_⟩
    intro j _ hj
    exact ⟨hj,fun e => (Nat.lt_irrefl _ e).elim,fun _ _ _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨w,v⟩ := ih (by omega)
    rw [successors]
    dsimp only
    refine ⟨by rw [w]; omega,?_⟩
    intro j hj hle
    split
    next e =>
      obtain ⟨u,r,f⟩ := v (n-(k+1)+1) (by omega) (by omega)
      split
      next g => exact ⟨by omega,fun _ => g,fun _ hy _ _ => by omega⟩
      next g =>
        refine ⟨by omega,r,?_⟩
        intro y hy h' hr
        have ne : y ≠ n-(k+1) := fun he => g (he ▸ hr)
        exact f y (by omega) h' hr
    next => exact v j (by omega) hle

def starts (z : Label) := [0,z.left.hi+1,z.right.hi+1]

lemma find_missing (z : Label) (x : ℕ) (miss : ¬ z.has x) :
    ∃ j ∈ starts z, j ≤ x ∧ ∀ i, j ≤ i → i ≤ x → ¬ z.has i := by
  let a := if z.left.hi < x then z.left.hi+1 else 0
  let b := if z.right.hi < x then z.right.hi+1 else 0
  refine ⟨max a b,?_,?_,?_⟩
  · simp only [starts,List.mem_cons,List.not_mem_nil,or_false]
    unfold a b
    split_ifs <;> omega
  · unfold a b
    split_ifs <;> omega
  · intro i hi hx
    simp only [Label.has,Span.has] at miss ⊢
    unfold a b at hi
    split_ifs at hi <;> omega

/-- Real child sizes. A bare leaf which has no stored proper clade
above it gets zero. Sizes refer to the original row indices. -/
def childSizes (H : Family n) (W : Rows n) (x : Fin n) :=
  (H.filter fun d => d ⊂ W ∧ x ∈ d).image Finset.card

def childSize (H : Family n) (W : Rows n) (x : Fin n) :=
  let a := childSizes H W x
  if h : a.Nonempty then a.max' h else 0

lemma child_test (b : Base M s) (h : Local M s W S)
    (hs : S.Nonempty) (x : Fin n) (hx : x ∈ W \ S) :
    childSize s.H W x = W.card-S.card ↔ W \ S ∈ s.H := by
  let C := childSizes s.H W x
  have sub := h.wide.1
  have wt : (W \ S).card = W.card-S.card := Finset.card_sdiff_of_subset sub
  have pos : 0 < W.card-S.card := wt ▸ Finset.card_pos.mpr ⟨_,hx⟩
  have lt : W \ S ⊂ W := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨Finset.sdiff_subset,fun f => (Finset.mem_sdiff.mp (f (sub hi))).2 hi⟩
  have aux : ∀ k ∈ C, ∃ d ∈ s.H, d ⊆ W \ S ∧ d.card = k := by
    intro k hk
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hd,hl,hx'⟩ := Finset.mem_filter.mp hd
    refine ⟨d,hd,?_,rfl⟩
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨hl.1 hy,?_⟩
    intro he
    have hm : (d ∩ S).Nonempty := ⟨y,Finset.mem_inter.mpr ⟨hy,he⟩⟩
    exact (Finset.mem_sdiff.mp hx).2 (h.hit b hd hl hm hx')
  change (if e : C.Nonempty then C.max' e else 0) = _ ↔ _
  constructor
  · intro eq
    split at eq
    next e =>
      obtain ⟨d,hd,hd',he⟩ := aux _ (Finset.max'_mem _ e)
      have same := Finset.eq_of_subset_of_card_le hd' (by omega)
      exact same ▸ hd
    next => omega
  · intro hg
    have mem : (W \ S).card ∈ C :=
      Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hg,lt,hx⟩,rfl⟩
    have e : C.Nonempty := ⟨_,mem⟩
    obtain ⟨d,_,hl,he⟩ := aux _ (Finset.max'_mem _ e)
    have hi := Finset.le_max' _ _ mem
    have le := Finset.card_le_card hl
    simp only [e, ↓reduceDIte]
    omega

def gapProbe (u : Layout n) (H : Family n) (W : Rows n) (z : Label)
    (sz : ℕ) (nextRow : ℕ → ℕ) (j : ℕ) :=
  let y := nextRow j
  if hy : y < n then
    decide (¬ (z.left.lo ≤ y ∧ y ≤ z.left.hi ∨ z.right.lo ≤ y ∧ y ≤ z.right.hi) ∧
      childSize H W (u.order.symm ⟨y,hy⟩) = W.card-sz)
  else false

def oneChild (u : Layout n) (H : Family n) (W : Rows n) (z : Label) (sz : ℕ) :=
  let nextRow := successors (marks u W) n n
  (starts z).any (gapProbe u H W z sz nextRow.1)

/-- All records of the selected owner use the same successor table.
A support equal to the owner is handled directly by its stored size. -/
theorem complement_lookup (u : Layout n) (M : Bank n m) (s : Store n m)
    (W S : Rows n) (z : Label) (b : Base M s) (h : Local M s W S)
    (hp : S.Nonempty) (hb : z.left.hi < n ∧ z.right.hi < n)
    (he : ∀ x, z.has (u.rank x) ↔ x ∈ S) :
    (successors (marks u W) n n).2 = 2+9*n ∧
    (S.card = W.card ∨ oneChild u s.H W z S.card = true ↔ S ∈ s.H ∨ W \ S ∈ s.H) := by
  let R := marks u W
  let t := (successors R n n).1
  obtain ⟨w,ok⟩ := successors_spec R n n le_rfl
  have atRow : ∀ i : Fin n, R i.val = true ↔ u.order.symm i ∈ W := by
    intro i
    simp [R,marks]
  have ep : ∀ i : Fin n, z.has i.val ↔ u.order.symm i ∈ S := by
    intro i
    simpa only [Layout.rank,Equiv.apply_symm_apply] using he (u.order.symm i)
  refine ⟨w,?_⟩
  constructor
  · rintro (eq | a)
    · right
      have hu := Finset.eq_of_subset_of_card_le h.wide.1 eq.ge
      rw [hu,Finset.sdiff_self]
      exact b.zero
    right
    obtain ⟨j,hj,hg⟩ := List.any_eq_true.mp a
    have le : j ≤ n := by
      simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    have hh := (ok j (by omega) le).2.1
    change gapProbe u s.H W z S.card t j = true at hg
    unfold gapProbe at hg
    dsimp only at hg
    split at hg
    next hi =>
      have inside := (atRow ⟨t j,hi⟩).mp (hh hi)
      obtain ⟨miss,e⟩ := of_decide_eq_true hg
      exact (child_test b h hp _ (Finset.mem_sdiff.mpr
        ⟨inside,mt (ep ⟨t j,hi⟩).mpr miss⟩)).mp e
    next => contradiction
  · rintro (old | old)
    · left
      exact congrArg Finset.card (Finset.Subset.antisymm h.wide.1 (h.wide.2 _ old Finset.Subset.rfl))
    by_cases eq : S.card = W.card
    · exact Or.inl eq
    right
    obtain ⟨x,hx⟩ := Finset.exists_of_ssubset (show S ⊂ W from
      Finset.ssubset_iff_subset_ne.mpr ⟨h.wide.1,fun e => eq (congrArg Finset.card e)⟩)
    obtain ⟨j,hj,le,seg⟩ := find_missing z (u.rank x) (mt (he x).mp hx.2)
    obtain ⟨lo,hit,minimal⟩ := ok j (by omega) (le.trans (u.order x).isLt.le)
    have hi : t j ≤ u.rank x := minimal _ le (u.order x).isLt ((mark_at u W x).mpr hx.1)
    have lt := hi.trans_lt (u.order x).isLt
    have hole : ¬ z.has (t j) := seg _ lo hi
    have mem := (atRow ⟨t j,lt⟩).mp (hit lt)
    have size := (child_test b h hp _ (Finset.mem_sdiff.mpr
      ⟨mem,mt (ep ⟨t j,lt⟩).mpr hole⟩)).mpr old
    refine List.any_eq_true.mpr ⟨j,hj,?_⟩
    change gapProbe u s.H W z S.card t j = true
    simp only [gapProbe, lt, ↓reduceDIte]
    exact decide_eq_true ⟨hole,size⟩

end PersistentPhylogeny.Run
