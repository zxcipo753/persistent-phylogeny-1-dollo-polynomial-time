module

public import PersistentPhylogeny.Online
public import PersistentPhylogeny.DenseCosts

@[expose] public section

namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ} {M : Bank n m} {L : Rule (Fin m) n}
  {s t : Store n m} {W : Rows n}

/-- The two branches following the pass use the same reduced bank.
All refused complements generate a single compulsory queue. -/
def continueAt (u : Layout n) (M : Bank n m) (L : Rule (Fin m) n)
    (s : Store n m) (W : Rows n) : Job n m :=
  let r := rest M s W
  let ds := forcedList M L s W
  if ds = [] then
    if (assigned M r W).Nonempty then
      let z := race M L r (candidatesAt u M r W)
      ⟨z.1,z.2.1,z.2.2⟩
    else ⟨some r,0,[]⟩
  else
    let j := launch M r ds
    ⟨completeJob L j,j.ticks,j.qs⟩

def phase (u : Layout n) (M : Bank n m) (L : Rule (Fin m) n)
    (s : Store n m) (W : Rows n) :=
  bill (n+m+n*(easy M s W).card) (ask M W (request M s W)) (continueAt u M L s W)

def doneCredit (t : Option (Store n m)) :=
  match t with
  | none => 0
  | some r => 3*reserve r

def newNode (s t : Store n m) := ∃ d ∈ t.H, d ∉ s.H

structure Result (M : Bank n m) (L : Rule (Fin m) n)
    (s : Store n m) (W : Rows n) (z : Job n m) : Prop where
  legal : LegalLog (rest M s W).live (support M) z.qs
  credit : n*z.qs.length ≤ z.ticks
  cost : z.ticks+doneCredit z.out ≤ 3*(charge n m+reserve (rest M s W))+
    n*(forcedList M L s W).length
  no : z.out = none → ¬ Possible M L s
  yes : ∀ t, z.out = some t → Keeps M L (rest M s W) (forcedList M L s W) t ∧
    (newNode s t ∨ W ∈ spent M t)

lemma run_continue (u : Layout n) (hn : 0 < n) (hm : 0 < m) (sm : Small M)
    (a : Base M s) (hd : Downward s.live L) (fit : FitsInput u M s.live)
    (hw : W ∈ s.H) :
    Result M L s W (continueAt u M L s W) := by
  let r := rest M s W
  let ds := forcedList M L s W
  have b := rest_base a W
  have sub : r.live ⊆ s.live := Finset.sdiff_subset
  have f : FitsInput u M r.live := fun h i hi => fit h i (sub hi)
  unfold continueAt
  dsimp only
  split
  next e =>
    split
    next he =>
      have ok := candidates_ok u hn hm b (opened hw he) f
      obtain ⟨lg,cr,lim,no,yes⟩ := race_ok L hn hm sm b (hd.mono sub) ok
      let z := race M L r (candidatesAt u M r W)
      refine ⟨lg,cr,?_,fun h p => no h (p.mono sub Finset.Subset.rfl),?_⟩
      · change z.2.1+doneCredit z.1 ≤ _
        cases h : z.1 with
        | none => exact lim.trans (Nat.le_add_right _ _)
        | some t => exact (yes _ h).2.2.2.trans (Nat.le_add_right _ _)
      · intro t ht
        obtain ⟨ht',ex,hx,_⟩ := yes t ht
        exact ⟨⟨ht',ex,by rw [e]; simp⟩,Or.inl hx⟩
    next he =>
      refine ⟨LegalLog.nil _ _,by simp,?_,?_,?_⟩
      · change 0+3*reserve (rest M s W) ≤ _
        omega
      · intro h
        change some (rest M s W) = none at h
        contradiction
      · intro t h
        change some (rest M s W) = some t at h
        obtain rfl := Option.some.inj h
        exact ⟨⟨b,unchanged _ _ _,by rw [e]; simp⟩,
          Or.inr (Finset.mem_filter.mpr ⟨hw,Finset.not_nonempty_iff_eq_empty.mp he⟩)⟩
  next e =>
    have sat : ∀ d ∈ ds, Saturated M d := by
      intro d hg
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
      exact column M i
    obtain ⟨lg,cr,lim,yes,no⟩ := launched M r L hn hm sm b ds sat
    let j := launch M r ds
    refine ⟨lg,cr,?_,fun h p => no h (must_pass a hw hd p),?_⟩
    · change j.ticks+doneCredit (completeJob L j) ≤ 3*(charge n m+reserve r)+n*ds.length
      change j.ticks ≤ _ at lim
      unfold charge
      cases h : completeJob L j with
      | none => rw [doneCredit]; omega
      | some t =>
        have hh : j.ticks+reserve t = n+m+n*ds.length+reserve r := (yes _ h).2
        have hres : reserve t ≤ reserve r :=
          Nat.add_le_add
            (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Finset.card_le_card (yes _ h).1.2.1.1) _))
            (Nat.mul_le_mul_left _ (Finset.card_le_card (yes _ h).1.2.1.2.1))
        rw [doneCredit]
        omega
    · intro t ht
      have keep := (yes t ht).1
      refine ⟨keep,Or.inl ?_⟩
      have ne : ds ≠ [] := e
      have hex : ∃ d, d ∈ ds := by
        cases hds : ds with
        | nil => exact (ne hds).elim
        | cons d l => exact ⟨d,List.mem_cons_self⟩
      obtain ⟨d,hg⟩ := hex
      refine ⟨d,keep.2.2 (List.mem_toFinset.mpr hg),?_⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
      have hd' := (ids_mem (denied M L s W) i).mp hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hd').1).2

structure Step (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m) (j : Job n m) :
    Prop where
  legal : LegalLog s.live (support M) j.qs
  credit : n*j.qs.length ≤ j.ticks
  cost : j.ticks+doneCredit j.out ≤ 8*(n+m)+3*reserve s
  no : j.out = none → ¬ Possible M L s
  yes : ∀ t, j.out = some t → Base M t ∧ Extends M L s t ∧ progress M s < progress M t

lemma phase_ok (u : Layout n) (hn : 0 < n) (hm : 0 < m) (sm : Small M)
    (a : Base M s) (hd : Downward s.live L) (fit : FitsInput u M s.live)
    (hw : W ∈ s.H) (ha : (assigned M s W).Nonempty) :
    Step M L s (phase u M L s W) := by
  have p := run_continue u hn hm sm a hd fit hw
  have hs : easy M s W ⊆ s.live := fun _ h => (easy_mem h).1
  have hq : request M s W ⊆ easy M s W := Finset.filter_subset _ _
  have he := Finset.card_le_card hq
  have hlen : (forcedList M L s W).length ≤ (easy M s W).card := by
    rw [forcedList,List.length_map,ids_length]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans he
  have hbal : reserve (rest M s W) + 3*(n*(easy M s W).card) = reserve s := by
    have hcard : (s.live \ easy M s W).card+(easy M s W).card = s.live.card := by
      rw [Finset.card_sdiff_of_subset hs]
      have := Finset.card_le_card hs
      omega
    simp only [reserve,rest]
    rw [← hcard]
    ring
  have lg : LegalLog s.live (support M) (ask M W (request M s W)) := by
    intro q h
    obtain ⟨i,hi,rfl⟩ := (ask_mem _ _ _ _).mp h
    exact ⟨hs (hq hi),Finset.sdiff_disjoint⟩
  refine ⟨lg.append p.legal Finset.sdiff_subset,?_,?_,p.no,?_⟩
  · simp only [phase,bill,List.length_append,Nat.mul_add,ask,List.length_map,ids_length]
    have := Nat.mul_le_mul_left n he
    have := p.credit
    omega
  · simp only [phase,bill]
    have e := p.cost
    unfold charge at e
    have := Nat.mul_le_mul_left n hlen
    omega
  · intro t ht
    obtain ⟨⟨v,ex,keep⟩,nov⟩ := p.yes t ht
    have hx := save_easy a hw hd ex keep
    refine ⟨v,hx,progress_lt a hx (nov.imp_right ?_)⟩
    intro h
    exact ⟨W,h,fun h' => ha.ne_empty (Finset.mem_filter.mp h').2⟩

end PersistentPhylogeny.Run
