module

public import PersistentPhylogeny.RunQueue

@[expose] public section

namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ}

/-- Denotation of the least-container pointer. On insertion the only
possible change is to point to the new node. The empty support has its
own sentinel. -/
def locate (H : Family n) (S : Rows n) : Rows n :=
  Finset.univ.filter fun x => ∀ d ∈ H, S ⊆ d → x ∈ d

lemma enclosed (H : Family n) (S : Rows n) : S ⊆ locate H S :=
  fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ h => h hx⟩

lemma least {H : Family n} {S d : Rows n} (hd : d ∈ H) (hs : S ⊆ d) :
    locate H S ⊆ d := fun _ hx => (Finset.mem_filter.mp hx).2 _ hd hs

variable {M : Bank n m} {L : Rule (Fin m) n} {s t : Store n m}
  {W d : Rows n} {i : Fin m}

lemma located (h : Base M s) (S : Rows n) : locate s.H S ∈ s.H := by
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha,hs',hm⟩ := exists_min_container h.lam hs ⟨_,h.top,Finset.subset_univ _⟩
    have eq : locate s.H S = a := Finset.Subset.antisymm (least ha hs')
      (fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ hb h' => hm _ hb h' hx⟩)
    rw [eq]
    exact ha
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    have eq := Finset.Subset.antisymm (least h.zero Finset.Subset.rfl)
      (enclosed s.H ∅)
    rw [eq]
    exact h.zero

lemma stable (a : Base M s) (h : s.H ⊆ t.H) (S : Rows n)
    (old : locate t.H S ∈ s.H) : locate s.H S = locate t.H S :=
  Finset.Subset.antisymm (least old (enclosed _ _))
    (least (h (located a S)) (enclosed _ _))

def redirect (old S d : Rows n) :=
  if S ⊆ d ∧ d.card < old.card then d else old

/-- A pointer change needs just the containment flag and two sizes.
The crossing flag has already retired every non-compatible label. -/
theorem redirect_spec (M : Bank n m) (s : Store n m) (d : Rows n)
    (a : Base M s) (b : Base M (after M s d)) (S : Rows n) :
    locate (after M s d).H S = redirect (locate s.H S) S d := by
  have sub : s.H ⊆ (after M s d).H := Finset.subset_insert _ _
  have hm := located b S
  have hl := least (sub (located a S)) (enclosed _ S)
  unfold redirect
  split
  next h =>
    rcases Finset.mem_insert.mp hm with he | he
    · exact he
    · have he' := stable a sub S he
      have hk := Finset.card_le_card (least (Finset.mem_insert_self d s.H) h.1)
      change (locate (after M s d).H S).card ≤ d.card at hk
      rw [← he'] at hk
      exact (Nat.not_lt_of_ge hk h.2).elim
  next h =>
    rcases Finset.mem_insert.mp hm with he | he
    · have he' := enclosed (after M s d).H S
      rw [he] at he' hl ⊢
      exact Finset.eq_of_subset_of_card_le hl (Nat.le_of_not_gt fun g => h ⟨he',g⟩)
    · exact (stable a sub S he).symm

def assigned (M : Bank n m) (s : Store n m) (W : Rows n) :=
  s.live.filter fun i => locate s.H (support M i) = W

def spent (M : Bank n m) (s : Store n m) :=
  s.H.filter fun W => assigned M s W = ∅

def progress (M : Bank n m) (s : Store n m) := s.H.card+(spent M s).card

lemma spent_mono (a : Base M s) (e : Extends M L s t) :
    spent M s ⊆ spent M t := by
  intro x hx
  obtain ⟨hh,he⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨e.1 hh,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro j hj
  obtain ⟨hj,eq⟩ := Finset.mem_filter.mp hj
  have hold : locate t.H (support M j) ∈ s.H := eq.symm ▸ hh
  have h : j ∈ assigned M s x :=
    Finset.mem_filter.mpr ⟨e.2.1 hj,(stable a e.1 _ hold).trans eq⟩
  rw [he] at h
  exact Finset.notMem_empty _ h

lemma progress_lt (a : Base M s) (e : Extends M L s t)
    (h : (∃ x ∈ t.H, x ∉ s.H) ∨ (∃ x ∈ spent M t, x ∉ spent M s)) :
    progress M s < progress M t := by
  have hr := spent_mono a e
  unfold progress
  rcases h with ⟨x,hx,hn⟩ | ⟨x,hx,hn⟩
  · exact Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card ⟨e.1,fun g => hn (g hx)⟩)
      (Finset.card_le_card hr)
  · exact Nat.add_lt_add_of_le_of_lt (Finset.card_le_card e.1)
      (Finset.card_lt_card ⟨hr,fun g => hn (g hx)⟩)

lemma progress_le (hn : 0 < n) (hm : 0 < m) (sm : Small M) (a : Base M s) :
    progress M s ≤ 2*limit n m := by
  have h := a.bound sm hn hm
  have g : (spent M s).card ≤ s.H.card := Finset.card_le_card (Finset.filter_subset _ _)
  unfold progress
  omega

/-- One scan of the chosen node's records. Equality and a one-node
complement are both removed. Only the second kind needs a query. -/
def easy (M : Bank n m) (s : Store n m) (W : Rows n) :=
  (assigned M s W).filter fun i => support M i ∈ s.H ∨ W \ support M i ∈ s.H

def rest (M : Bank n m) (s : Store n m) (W : Rows n) : Store n m :=
  ⟨s.H,s.live \ easy M s W⟩

def request (M : Bank n m) (s : Store n m) (W : Rows n) :=
  (easy M s W).filter fun i => support M i ∉ s.H

def denied (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m) (W : Rows n) :=
  (request M s W).filter fun i => L i (W \ support M i) = false

def forcedList (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m) (W : Rows n) :=
  (ids (denied M L s W)).map (support M)

lemma easy_mem (h : i ∈ easy M s W) : i ∈ s.live ∧ support M i ⊆ W := by
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
  exact ⟨hi,he ▸ enclosed _ _⟩

lemma requested (a : Base M s) (h : i ∈ request M s W) :
    i ∈ s.live ∧ support M i ⊂ W ∧ (support M i).Nonempty ∧ W \ support M i ∈ s.H := by
  obtain ⟨he,hn⟩ := Finset.mem_filter.mp h
  obtain ⟨hi,hsub⟩ := easy_mem he
  have eq := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hw : W ∈ s.H := eq ▸ located a _
  exact ⟨hi,Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun e => hn (e.symm ▸ hw)⟩,
    Finset.nonempty_iff_ne_empty.mpr (fun e => hn (e.symm ▸ a.zero)),
    (Finset.mem_filter.mp he).2.resolve_left hn⟩

lemma compulsory (a : Base M s) (hw : W ∈ s.H) {B : Fin m → Rows n}
    (w : Witness s.live (support M) s.H L B) (h : i ∈ denied M L s W) :
    support M i ∈ events s.live (support M) B s.H := by
  obtain ⟨hr,hno⟩ := Finset.mem_filter.mp h
  obtain ⟨hi,hs,hne,hc⟩ := requested a hr
  let E := events s.live (support M) B s.H
  have gain : support M i ∪ B i ∈ E := mem_gain hi
  have gap : W \ support M i ∈ E := mem_req hc
  have hd := (w.1 i hi).1
  have hin := gain_in_region w.2 (mem_req hw) gain (mem_loss hi) hd hne hs
  have sub : support M i ∪ B i ⊆ support M i := by
    intro x hx
    by_contra hnx
    have hx' := Finset.mem_sdiff.mpr ⟨hin hx,hnx⟩
    rcases (not_crosses_iff _ _).mp (w.2 _ gap _ gain) with u | u | u
    · have full : support M i ∪ B i = W := by
        refine Finset.Subset.antisymm hin ?_
        intro y hy
        by_cases e : y ∈ support M i
        · exact Finset.mem_union_left _ e
        · exact u (Finset.mem_sdiff.mpr ⟨hy,e⟩)
      have yes := (w.1 i hi).2
      rw [loss_eq hd full] at yes
      exact Bool.false_ne_true (hno.symm.trans yes)
    · obtain ⟨y,hy⟩ := hne
      exact (Finset.mem_sdiff.mp (u (Finset.mem_union_left _ hy))).2 hy
    · exact Finset.disjoint_left.mp u hx' hx
  exact (Finset.Subset.antisymm sub Finset.subset_union_left) ▸ gain

lemma must_pass (a : Base M s) (hw : W ∈ s.H) (hd : Downward s.live L)
    (p : Possible M L s) :
    Forced M L (rest M s W) (forcedList M L s W) := by
  obtain ⟨B,w⟩ := quiet_extension hd p a.lam a.quiet
  refine ⟨B,fun _ hi => w.1 _ (Finset.mem_sdiff.mp hi).1,
    w.2.mono (events_le ?_ (fun _ hi => mem_gain (Finset.mem_sdiff.mp hi).1)
      (fun _ hi => mem_loss (Finset.mem_sdiff.mp hi).1))⟩
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact mem_req h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact compulsory a hw w ((ids_mem _ _).mp hi)

lemma rest_base (a : Base M s) (W : Rows n) : Base M (rest M s W) :=
  a.shrink Finset.sdiff_subset

lemma save_easy (a : Base M s) (hw : W ∈ s.H) (hd : Downward s.live L)
    (h : Extends M L (rest M s W) t) (hs : (forcedList M L s W).toFinset ⊆ t.H) :
    Extends M L s t := by
  refine ⟨h.1,Finset.Subset.trans h.2.1 Finset.sdiff_subset,?_⟩
  intro j hj hn
  by_cases he : j ∈ easy M s W
  · have empty : support M j ∈ t.H → Saved M L t.H j := by
      intro hg
      exact ⟨∅,h.1 a.zero,by rw [Finset.union_empty]; exact hg,
        Finset.disjoint_empty_left _,(hd j hj).1⟩
    by_cases hg : support M j ∈ s.H
    · exact empty (h.1 hg)
    have hr : j ∈ request M s W := Finset.mem_filter.mpr ⟨he,hg⟩
    obtain ⟨_,hs',_,hc⟩ := requested a hr
    cases e : L j (W \ support M j)
    · have hm : j ∈ denied M L s W := Finset.mem_filter.mpr ⟨hr,e⟩
      exact empty (hs (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨j,(ids_mem _ _).mpr hm,rfl⟩)))
    · exact ⟨W \ support M j,h.1 hc,by
        rw [Finset.union_sdiff_of_subset hs'.1]
        exact h.1 hw,Finset.sdiff_disjoint,e⟩
  · exact h.2.2 j (Finset.mem_sdiff.mpr ⟨hj,he⟩) hn

end PersistentPhylogeny.Run
