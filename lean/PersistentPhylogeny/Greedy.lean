module

public import PersistentPhylogeny.Queries

@[expose] public section

/-! A deterministic polynomial-trial recognizer for indexed losses.
Each stage tests the full gain of a connected support component.
The successful pair can be restored after the recursive call by extension.
This routine is intended for explicit caps, where repeated tests are cheap. -/
namespace PersistentPhylogeny.Greedy

open Hereditary

variable {n m : ℕ} {F : Finset (Fin m)} {S B : Fin m → Rows n}
  {L : Rule (Fin m) n} {i : Fin m}

def region (F : Finset (Fin m)) (S : Fin m → Rows n) (i : Fin m) :=
  growComponent (F.image S) (S i)

def test (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n) (i : Fin m) : Bool :=
  if S i = ∅ then true else
    let W := region F S i
    L i (W \ S i) && (checkedClose (F.erase i) S {W,W \ S i} L).isSome

lemma contains (hi : i ∈ F) : S i ⊆ region F S i := by
  intro x hx
  have hs : S i ∈ F.image S := Finset.mem_image.mpr ⟨i,hi,rfl⟩
  rw [region,growComponent_eq_componentOf hs hx]
  exact edge_subset_componentOf hs hx hx

lemma bounded (w : Witness F S ∅ L B) (hi : i ∈ F)
    (hm : ∀ j ∈ F, (S j ∪ B j).card ≤ (S i ∪ B i).card) :
    region F S i ⊆ S i ∪ B i := by
  have hstep : ∀ X ⊆ S i ∪ B i, growStep (F.image S) X ⊆ S i ∪ B i := by
    intro X hx y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact hx h
    obtain ⟨Y,hY,hyY⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hY,⟨z,hz⟩⟩ := Finset.mem_filter.mp hY
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hY
    have hh : S j ∪ B j ⊆ S i ∪ B i := by
      rcases (not_crosses_iff _ _).mp (w.2 _ (mem_gain hj) _ (mem_gain hi)) with h | h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hm j hj)).symm.subset
      · obtain ⟨hzj,hzx⟩ := Finset.mem_inter.mp hz
        exact (Finset.disjoint_left.mp h (Finset.mem_union_left _ hzj) (hx hzx)).elim
    exact hh (Finset.mem_union_left _ hyY)
  have aux : ∀ k X, X ⊆ S i ∪ B i → growLoop (F.image S) k X ⊆ S i ∪ B i := by
    intro k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih =>
      intro X hx
      rw [growLoop]
      split
      · exact hx
      · exact ih _ (hstep _ hx)
  exact aux (n+1) (S i) Finset.subset_union_left

/-- Restriction of a feasible hierarchy suffices to certify the closure
test. Each crossed support lies entirely inside the selected component. -/
lemma passes (hd : Downward F L) (w : Witness F S ∅ L B) (hi : i ∈ F)
    (hm : ∀ j ∈ F, (S j ∪ B j).card ≤ (S i ∪ B i).card) : test F S L i = true := by
  by_cases he : S i = ∅
  · simp [test,he]
  let W := region F S i
  let H := events F S B ∅
  let K := insert W (H.image (· ∩ W))
  have hw : W ∈ activeComponents (F.image S) :=
    growComponent_mem_activeComponents (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
      (Finset.nonempty_iff_ne_empty.mpr he)
  have hsub : W ⊆ S i ∪ B i := bounded w hi hm
  have hl : Laminar K := by
    apply (w.2.restrict W).insert
    intro X hx
    obtain ⟨Y,_,rfl⟩ := Finset.mem_image.mp hx
    exact not_crosses_of_superset Finset.inter_subset_right
  have hD : W \ S i = B i ∩ W := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    exact ⟨fun h => ⟨(Finset.mem_union.mp (hsub h.1)).resolve_left h.2,h.1⟩,
      fun h => ⟨h.2,Finset.disjoint_left.mp (w.1 i hi).1 h.1⟩⟩
  have hc : Closed (F.erase i) S L K := by
    intro d hd' j hj hx
    have hj' := Finset.mem_of_mem_erase hj
    have hsmall : d ⊆ W := by
      rcases Finset.mem_insert.mp hd' with rfl | h
      · exact Finset.Subset.rfl
      · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp h
        exact Finset.inter_subset_right
    have hs : S j ⊆ W := by
      rcases edge_subset_or_disjoint_activeComponent hw (Finset.mem_image.mpr ⟨j,hj',rfl⟩)
        with h | h
      · exact h
      · obtain ⟨x,hx'⟩ := hx.1
        obtain ⟨hxd,hxj⟩ := Finset.mem_inter.mp hx'
        exact (Finset.disjoint_left.mp h hxj (hsmall hxd)).elim
    rcases Finset.mem_insert.mp hd' with h | h
    · exact (not_crosses_of_superset (h.symm ▸ hs) hx).elim
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp h
    have hcross : Crosses X (S j) := by
      obtain ⟨⟨x,hx'⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := hx
      obtain ⟨hxx,hxs⟩ := Finset.mem_inter.mp hx'
      obtain ⟨hyx,hys⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hzs,hzx⟩ := Finset.mem_sdiff.mp hz
      exact ⟨⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxx).1,hxs⟩⟩,
        ⟨y,Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hyx).1,hys⟩⟩,
        ⟨z,Finset.mem_sdiff.mpr ⟨hzs,fun h => hzx (Finset.mem_inter.mpr ⟨h,hs hzs⟩)⟩⟩⟩
    obtain ⟨h₁,h₂,h₃⟩ := w.closed X hX j hj' hcross
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,h₁,?_⟩),
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,h₂,?_⟩),
      (hd j hj').2 _ _ ?_ h₃⟩
    · rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hs]
    · ext x
      simp only [Finset.mem_inter,Finset.mem_sdiff]
      tauto
    · intro x h
      obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy).1,hn⟩
  have hq : ({W,W \ S i} : Family n) ⊆ K := by
    intro d h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp h,hD]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,mem_loss hi,rfl⟩)
  have ht : L i (W \ S i) = true := by
    rw [hD]
    exact (hd _ hi).2 _ _ Finset.inter_subset_left (w.1 _ hi).2
  simp only [test, he, ↓reduceIte, Bool.and_eq_true]
  exact ⟨ht,checked_of_closed hl hc (fun _ h _ => hq h)⟩

theorem some_trial (hd : Downward F L) (hf : F.Nonempty) (h : Feasible F S ∅ L) :
    ∃ i ∈ F, test F S L i = true := by
  obtain ⟨B,w⟩ := h
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image F (fun j => (S j ∪ B j).card) hf
  exact ⟨i,hi,passes hd w hi hm⟩

theorem retire (hd : Downward F L) (hi : i ∈ F) (ht : test F S L i = true) :
    Feasible F S ∅ L ↔ Feasible (F.erase i) S ∅ L := by
  by_cases he : S i = ∅
  · apply quiet_delete hi hd
    rw [he]
    exact fun _ _ => not_crosses_empty_left _
  let W := region F S i
  have hp : L i (W \ S i) = true ∧
      (checkedClose (F.erase i) S {W,W \ S i} L).isSome := by
    simp only [test, he, ↓reduceIte, Bool.and_eq_true] at ht
    exact ht
  have hg := Finset.erase_subset i F
  refine ⟨fun h => h.mono hg Finset.Subset.rfl,?_⟩
  intro h
  obtain ⟨b,hb⟩ := (extension (hd.mono hg) S {W,W \ S i}).mpr ⟨h,hp.2⟩
  apply restore hb (fun _ => W \ S i)
  intro j hj hn
  have eq : j = i := Classical.byContradiction (fun h' => hn (Finset.mem_erase.mpr ⟨h',hj⟩))
  subst j
  refine ⟨⟨Finset.sdiff_disjoint,hp.1⟩,?_,by simp⟩
  rw [Finset.union_sdiff_of_subset (show S i ⊆ W from contains hi)]
  exact Finset.mem_insert_self _ _

def first (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n) :
    List (Fin m) → Option (Fin m) × ℕ
  | [] => (none,0)
  | i :: rest =>
    if i ∈ F then
      if test F S L i then (some i,1)
      else
        let r := first F S L rest
        (r.1,r.2+1)
    else first F S L rest

lemma first_spec (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n)
    (xs : List (Fin m)) :
    (first F S L xs).2 ≤ xs.length ∧
    (∀ i, (first F S L xs).1 = some i → i ∈ F ∧ test F S L i = true) ∧
    ((first F S L xs).1 = none → ∀ i ∈ xs, i ∈ F → test F S L i ≠ true) := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    rw [first,List.length_cons]
    by_cases hx : x ∈ F
    · simp only [hx, ↓reduceIte]
      by_cases ht : test F S L x = true
      · simp only [ht, ↓reduceIte]
        simp [hx,ht]
      · simp only [ht]
        refine ⟨Nat.succ_le_succ ih.1,ih.2.1,?_⟩
        intro h i hi hF
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ht
        · exact ih.2.2 h i hi hF
    · simp only [hx, ↓reduceIte]
      refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,?_⟩
      intro h i hi hF
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (hx hF).elim
      · exact ih.2.2 h i hi hF

def step (S : Fin m → Rows n) (L : Rule (Fin m) n)
    (cont : Finset (Fin m) → Bool × ℕ) (F : Finset (Fin m)) : Bool × ℕ :=
  if F = ∅ then (true,0) else
    let a := first F S L (List.finRange m)
    match a.1 with
    | none => (false,a.2)
    | some i =>
      let r := cont (F.erase i)
      (r.1,a.2+r.2)

def loop (k : ℕ) (S : Fin m → Rows n) (L : Rule (Fin m) n) : Finset (Fin m) → Bool × ℕ :=
  Nat.rec (motive := fun _ => Finset (Fin m) → Bool × ℕ)
    (fun _ => (false,0)) (fun _ => step S L) k

theorem loop_spec (k : ℕ) (hd : Downward F L) (hk : F.card < k) (S : Fin m → Rows n) :
    ((loop k S L F).1 = true ↔ Feasible F S ∅ L) ∧ (loop k S L F).2 ≤ F.card * m := by
  induction k generalizing F with
  | zero => omega
  | succ k ih =>
    change ((step S L (loop k S L) F).1 = true ↔ _) ∧ (step S L (loop k S L) F).2 ≤ _
    unfold step
    by_cases he : F = ∅
    · simp only [he, ↓reduceIte]
      have hf : Feasible ∅ S ∅ L := by
        refine ⟨fun _ => ∅,by simp,?_⟩
        simpa [events] using (laminar_empty (α := Fin n))
      exact ⟨iff_of_true trivial hf,Nat.zero_le _⟩
    simp only [he, ↓reduceIte]
    obtain ⟨hc,hp,hn⟩ := first_spec F S L (List.finRange m)
    rw [List.length_finRange] at hc
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have cost : m ≤ F.card * m := Nat.le_mul_of_pos_left m hpos
    cases h : (first F S L (List.finRange m)).1 with
    | none =>
      have hf : ¬ Feasible F S ∅ L := by
        intro h'
        obtain ⟨i,hi,ht⟩ := some_trial hd (Finset.nonempty_iff_ne_empty.mpr he) h'
        exact hn h i (List.mem_finRange _) hi ht
      exact ⟨iff_of_false Bool.false_ne_true hf,hc.trans cost⟩
    | some i =>
      obtain ⟨hi,ht⟩ := hp i h
      have ha := Finset.card_erase_add_one hi
      obtain ⟨heq,hc'⟩ := ih (F := F.erase i) (hd.mono (Finset.erase_subset i F)) (by omega)
      refine ⟨heq.trans (retire hd hi ht).symm,?_⟩
      exact (Nat.add_le_add hc hc').trans (by rw [← ha,Nat.add_mul,Nat.one_mul,Nat.add_comm])

theorem recognize_caps (S : Fin m → Rows n) (L : Rule (Fin m) n)
    (hd : Downward Finset.univ L) :
    ((loop (m+1) S L Finset.univ).1 = true ↔ Feasible Finset.univ S ∅ L) ∧
      (loop (m+1) S L Finset.univ).2 ≤ m*m := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    loop_spec (m+1) hd (by simp) S

end PersistentPhylogeny.Greedy
