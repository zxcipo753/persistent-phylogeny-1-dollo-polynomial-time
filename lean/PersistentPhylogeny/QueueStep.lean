module

public import PersistentPhylogeny.QueueScan
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PersistentPhylogeny.QueueScan

open Hereditary WordMasks

variable {n m : ℕ}

def same (d x : Rows n) : Cost Bool :=
  let p := extra d x
  let q := extra x d
  (!(p.1 || q.1),p.2+q.2+2)

lemma same_eq (d x : Rows n) :
    same d x = (decide (d = x),8+16*n) := by
  rw [same,extra_eq,extra_eq]
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) ?_
  · have h : ∀ a : Bool, (!a) = true ↔ ¬ a = true := by intro a; cases a <;> decide
    simp only [h,Bool.or_eq_true,decide_eq_true_eq,not_or,
      Finset.not_nonempty_iff_eq_empty,Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun e => Finset.Subset.antisymm e.1 e.2,fun e => ⟨e.subset,e.symm.subset⟩⟩
  · dsimp only
    omega

/-- A failed proposal, a skipped proposal, or a fresh insertion. -/
def screen (d : Rows n) (H : List (Rows n)) : Cost (Option Bool) :=
  let x := existsBit (crosses d) H
  let y := existsBit (same d) H
  let z := size d
  (if x.1 then none else some (!(y.1 || decide (z.1 = 0))),x.2+y.2+z.2+6)

lemma screen_eq (d : Rows n) (H : List (Rows n)) :
    ((screen d H).1 = none ↔ ∃ x ∈ H, Crosses d x) ∧
    (∀ b, (screen d H).1 = some b →
      (∀ x ∈ H, ¬ Crosses d x) ∧ (b = true ↔ d ∉ H ∧ d.Nonempty)) ∧
    (screen d H).2 ≤ 14+5*n+H.length*(27+39*n) := by
  obtain ⟨ex,cx⟩ := exists_spec (crosses d) (crossCost n)
    (fun x => by rw [crosses_eq]) H
  obtain ⟨ey,cy⟩ := exists_spec (same d) (8+16*n) (fun x => by rw [same_eq]) H
  have hx : (existsBit (crosses d) H).1 = true ↔ ∃ x ∈ H, Crosses d x := by
    simpa only [crosses_eq,decide_eq_true_eq] using ex
  have hy : (existsBit (same d) H).1 = true ↔ d ∈ H := by
    simpa [same_eq] using ey
  rw [screen,size_eq]
  dsimp only
  refine ⟨by simp [hx],?_,?_⟩
  · intro b h
    split at h
    next => contradiction
    next hn =>
      have hnc : ∀ x ∈ H, ¬ Crosses d x := fun x hm hc => hn (hx.mpr ⟨x,hm,hc⟩)
      obtain rfl := Option.some.inj h
      refine ⟨hnc,?_⟩
      cases he : (existsBit (same d) H).1
      · have hd : d ∉ H := fun h' => Bool.false_ne_true (he.symm.trans (hy.mpr h'))
        simp [hd,Finset.card_eq_zero,Finset.nonempty_iff_ne_empty]
      · simp [hy.mp he]
  · rw [cx,cy,crossCost]
    exact le_of_eq (by ring)

structure Ready (F : Rows m) (S : Fin m → Rows n) (H : List (Rows n)) (c : Cursor m n) :
    Prop where
  unique : H.Nodup
  positive : ∀ x ∈ H, x.Nonempty
  lam : Laminar H.toFinset
  quiet : ∀ x ∈ H, Quiet c.live S x
  sub : c.live ⊆ F
  retired : ∀ j ∈ F, j ∉ c.live → ∃ x ∈ H, Crosses x (S j)
  legal : LegalLog F S c.log
  size : c.log.length+c.live.card = F.card

def Holds (S : Fin m → Rows n) (H : List (Rows n)) (c : Cursor m n)
    (L : Rule (Fin m) n) (K : Family n) : Prop :=
  (∀ a ∈ H, a ∈ K) ∧ Satisfies S c L K

def pop (c : Cursor m n) (xs : List (Rows n)) : Cursor m n := {c with stack := xs}

def dispatch (S : Fin m → Rows n) (d : Rows n) (c : Cursor m n) :=
  scan S d c (List.finRange m)

variable {F : Rows m} {S : Fin m → Rows n} {H : List (Rows n)} {c : Cursor m n}
  {d : Rows n} {xs : List (Rows n)}

lemma pop_ready (h : Ready F S H c) (xs : List (Rows n)) : Ready F S H (pop c xs) :=
  ⟨h.unique,h.positive,h.lam,h.quiet,h.sub,h.retired,h.legal,h.size⟩

lemma skipped (e : c.stack = d :: xs)
    (hn : ¬ (d ∉ H ∧ d.Nonempty)) (L : Rule (Fin m) n) (K : Family n) :
    Holds S H c L K ↔ Holds S H (pop c xs) L K := by
  simp only [Holds,Satisfies,pop,e,List.forall_mem_cons]
  constructor
  · exact fun ⟨a,b,g,_,f⟩ => ⟨a,b,g,f⟩
  · rintro ⟨a,b,g,f⟩
    refine ⟨a,b,g,fun hd => a d ?_,f⟩
    by_contra hd'
    exact hn ⟨hd',hd⟩

lemma dispatched (h : Ready F S H c) (e : c.stack = d :: xs) (hd : d.Nonempty)
    (hf : d ∉ H) (ok : ∀ x ∈ H, ¬ Crosses d x) :
    let u := dispatch S d (pop c xs)
    Ready F S (d::H) u.1 ∧ mass u.1+1 = mass c ∧ u.2 ≤ 2+m*(44+38*n) ∧
    ∀ L K, Laminar K → (Holds S H c L K ↔ Holds S (d::H) u.1 L K) := by
  obtain ⟨a,w⟩ := scan_spec S d (pop c xs) (List.finRange m)
  rw [List.length_finRange] at w
  let r := (dispatch S d (pop c xs)).1
  have ha : Pass S d (pop c xs) r (List.finRange m) := a
  refine ⟨⟨List.nodup_cons.mpr ⟨hf,h.unique⟩,List.forall_mem_cons.mpr ⟨hd,h.positive⟩,
    ?_,?_,Finset.Subset.trans ha.subset h.sub,?_,ha.legal F h.sub h.legal,
    ha.accounted.trans h.size⟩,?_,w,?_⟩
  · rw [List.toFinset_cons]
    exact h.lam.insert (fun x hx => ok x (List.mem_toFinset.mp hx))
  · intro x hx i hi
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha.clear _ (List.mem_finRange _) hi
    · exact h.quiet x hx i (ha.subset hi)
  · intro j hj hn
    by_cases hg : j ∈ c.live
    · exact ⟨d,List.mem_cons_self,ha.removed j hg hn⟩
    · obtain ⟨x,hx,hc⟩ := h.retired j hj hg
      exact ⟨x,List.mem_cons_of_mem _ hx,hc⟩
  · change mass r + 1 = _
    rw [ha.conserved,mass,mass,e]
    simp only [pop,List.length_cons]
    omega
  · intro L K hl
    constructor
    · rintro ⟨hh,hc⟩
      unfold Satisfies at hc
      rw [e,List.forall_mem_cons] at hc
      have hk := hc.2.2.1 hd
      exact ⟨List.forall_mem_cons.mpr ⟨hk,hh⟩,(ha.equiv L K hl hk).mp
        ⟨hc.1,hc.2.1,hc.2.2.2⟩⟩
    · rintro ⟨hh,hc⟩
      obtain ⟨hk,hh⟩ := List.forall_mem_cons.mp hh
      obtain ⟨cl,log,st⟩ := (ha.equiv L K hl hk).mpr hc
      refine ⟨hh,cl,log,?_⟩
      rw [e,List.forall_mem_cons]
      exact ⟨fun _ => hk,st⟩

end PersistentPhylogeny.QueueScan
