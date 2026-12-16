module

public import PersistentPhylogeny.RunLoop

@[expose] public section

/-! Recover the unique smallest gain of each nonempty support by
marking its leaves in the final hierarchy. Read one previous row
placement before painting an event. This computes all parents in the
same pass that produces the final placements. -/
namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ} {A : Fin m → Bool} {M : Bank n m} {L : Rule (Fin m) n}
  {s : Store n m}

def loss (H : Family n) (S : Rows n) := locate H S \ S

lemma saved_pair (h : Base M s) (hd : Downward (inactive A) L)
    {i : Fin m} (hi : i ∈ inactive A) (hs : Saved M L s.H i) :
    support M i ∪ loss s.H (support M i) ∈ s.H ∧
    loss s.H (support M i) ∈ s.H ∧ L i (loss s.H (support M i)) = true := by
  let S := support M i
  let g := locate s.H S
  have hg : g ∈ s.H := located h S
  have sub : S ⊆ g := enclosed _ _
  unfold loss
  rw [Finset.union_sdiff_of_subset sub]
  refine ⟨hg,?_⟩
  by_cases hf : S ∈ s.H
  · have eq : g = S := Finset.Subset.antisymm (least hf Finset.Subset.rfl) sub
    change g \ S ∈ s.H ∧ L i (g \ S) = true
    rw [eq,Finset.sdiff_self]
    exact ⟨h.zero,(hd _ hi).1⟩
  obtain ⟨b,hb,ha,hj,hy⟩ := hs
  have hp : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => hf (e.symm ▸ h.zero))
  have he : g = S ∪ b := by
    refine Finset.Subset.antisymm (least ha Finset.subset_union_left)
      (Finset.union_subset sub ?_)
    rcases (not_crosses_iff _ _).mp (h.lam b hb g hg) with q | q | q
    · exact q
    · obtain ⟨x,hx⟩ := hp
      exact (Finset.disjoint_left.mp hj (q (sub hx)) hx).elim
    · have eg : g = S := Finset.Subset.antisymm (fun x hx =>
        (Finset.mem_union.mp (least ha Finset.subset_union_left hx)).resolve_right
          (fun h' => Finset.disjoint_left.mp q h' hx)) sub
      exact (hf (eg ▸ hg)).elim
  have eq : b = g \ S := loss_eq hj he.symm
  change g \ S ∈ s.H ∧ L i (g \ S) = true
  rw [← eq]
  exact ⟨hb,hy⟩

lemma completion (h : solution A M L s) (hd : Downward (inactive A) L) :
    IsCompletion (inactiveSupports A M) (activeZeroSets A M) (loss s.H) ∧
      ∀ i ∈ inactive A, L i (loss s.H (support M i)) = true := by
  have hp := fun i hi => saved_pair h.1 hd hi (h.2.2 i hi)
  refine ⟨⟨fun _ _ => Finset.sdiff_disjoint,h.1.lam.mono ?_⟩,
    fun i hi => (hp i hi).2.2⟩
  intro d hg
  rcases Finset.mem_union.mp hg with hg | hg
  · rcases Finset.mem_union.mp hg with hg | hg
    · exact h.2.1 hg
    obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (hp i hi).1
  · obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (hp i hi).2.1

structure Paint (n k : ℕ) where
  last : Fin n → Fin (k+1)
  parent : Fin k → Fin (k+1)
  work : ℕ

variable {k : ℕ}

/-- E is indexed in stable decreasing size order. The last-row array
initially contains the root. Each step does two row scans, one to pick
a member and one to paint, with a single indexed parent write. -/
def paint (E : Fin k → Rows n) : (i : ℕ) → i ≤ k → Paint n k
  | 0, _ => ⟨fun _ => 0,fun _ => 0,2+n+k⟩
  | i+1, h =>
    let a := paint E i (Nat.le_of_lt h)
    let j : Fin k := ⟨i,h⟩
    let p := if e : (E j).Nonempty then a.last ((E j).min' e) else 0
    ⟨fun x => if x ∈ E j then j.succ else a.last x,
      fun v => if v = j then p else a.parent v,a.work+12+12*n⟩

lemma placements (E : Fin k → Rows n) (i : ℕ) (h : i ≤ k) :
    (paint E i h).work = 2+n+k+i*(12+12*n) ∧
    ∀ x, (paint E i h).last x = findLastIdx (fun j => decide (x ∈ E j)) i h := by
  induction i with
  | zero => simp [paint,findLastIdx]
  | succ i ih =>
    obtain ⟨hw,he⟩ := ih (Nat.le_of_lt h)
    constructor
    · simp only [paint,hw,Nat.succ_mul]
      omega
    · intro x
      simp only [paint,findLastIdx,decide_eq_true_eq,he]
      split <;> rfl

lemma find_congr (P Q : Fin k → Bool) (i : ℕ) (hi : i ≤ k)
    (h : ∀ j, j.val < i → P j = Q j) :
    findLastIdx P i hi = findLastIdx Q i hi := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [findLastIdx,findLastIdx,h ⟨i,hi⟩ (Nat.lt_succ_self _)]
    split
    · rfl
    · exact ih _ (fun j hj => h _ (Nat.lt_succ_of_lt hj))

lemma parents (E : Fin k → Rows n) (hn : ∀ i, (E i).Nonempty)
    (hl : ∀ i j, ¬ Crosses (E i) (E j))
    (ho : ∀ i j : Fin k, i.val ≤ j.val → (E j).card ≤ (E i).card)
    (i : ℕ) (h : i ≤ k) (j : Fin k) (hj : j.val < i) :
    (paint E i h).parent j = findLastIdx (fun a => decide (E j ⊆ E a)) j.val j.isLt.le := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [paint]
    dsimp only
    split
    next e =>
      subst j
      let v : Fin k := ⟨i,h⟩
      let x := (E v).min' (hn v)
      have hx : x ∈ E v := Finset.min'_mem _ _
      have hnv : (E ⟨i,h⟩).Nonempty := hn v
      simp only [hnv,↓reduceDIte,(placements E i _).2]
      apply find_congr
      intro a ha
      rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
      refine ⟨fun he => ?_,fun hs => hs hx⟩
      rcases (not_crosses_iff _ _).mp (hl v a) with r | r | r
      · exact r
      · exact (Finset.eq_of_subset_of_card_le r (ho a v ha.le)).symm.subset
      · exact (Finset.disjoint_left.mp r hx he).elim
    next e =>
      have ne : j.val ≠ i := fun eq => e (Fin.ext eq)
      exact ih _ (by omega)

def eventsOf (A : Fin m → Bool) (M : Bank n m) (H : Family n) :=
  sortedEventPairs A M (loss H)

def printTree (A : Fin m → Bool) (M : Bank n m) (H : Family n) :=
  let l := eventsOf A M H
  paint (fun i => (l.get i).1) l.length le_rfl

/-- Stable integer-key sort, indexed by sizes in [0,n]. The tree's
denotation is the core builder. The two equalities identify its entire
parent and placement arrays with one forward paint pass. -/
theorem emission (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (hd : Downward (inactive A) L) (h : solution A M L s) :
    let T := buildCompactTree A M (loss s.H)
    let p := printTree A M s.H
    Output M L T ∧ p.parent = T.parent ∧ p.last = T.rowVertex ∧
      p.work ≤ 2+n+2*m+2*m*(12+12*n) := by
  obtain ⟨hc,hy⟩ := completion h hd
  have hv := assemble hd hc hy
  let l := eventsOf A M s.H
  let E := fun i => (l.get i).1
  obtain ⟨hp,hl⟩ := sortedEventPairs_nonempty_and_laminar hc
  obtain ⟨hw,he⟩ := placements E l.length le_rfl
  have hb : l.length ≤ 2*m := hv.1
  refine ⟨hv,funext (fun j => parents E hp hl (fun _ _ h' =>
    sortedEventPairs_card_antitone A M (loss s.H) h') l.length le_rfl j j.isLt),
    funext he,hw.trans_le ?_⟩
  exact Nat.add_le_add (Nat.add_le_add_left hb _) (Nat.mul_le_mul_right _ hb)

end PersistentPhylogeny.Run
