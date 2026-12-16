module

public import PersistentPhylogeny.WordClosure

@[expose] public section

/-! Process the crossings of a single new clade against the live
column bank. Every retired column pays for exactly two stack entries
and one deferred query. The scan itself has no oracle access. -/
namespace PersistentPhylogeny.QueueScan

open Hereditary WordMasks

structure Cursor (m n : ℕ) where
  live : Rows m
  stack : List (Rows n)
  log : List (Query m n)

variable {m n : ℕ}

def mass (c : Cursor m n) := c.stack.length+2*c.live.card

def replies (L : Rule (Fin m) n) (xs : List (Query m n)) :=
  ∀ p ∈ xs, L p.1 p.2 = true

def Satisfies (S : Fin m → Rows n) (c : Cursor m n) (L : Rule (Fin m) n) (K : Family n) :=
  Closed c.live S L K ∧ replies L c.log ∧ ∀ a ∈ c.stack, a.Nonempty → a ∈ K

def retire (S : Fin m → Rows n) (d : Rows n) (c : Cursor m n) (i : Fin m) : Cursor m n :=
  ⟨c.live.erase i,(d ∪ S i)::(d \ S i)::c.stack,(i,d \ S i)::c.log⟩

variable {S : Fin m → Rows n} {d : Rows n} {c : Cursor m n} {i : Fin m}

lemma retire_correct (hi : i ∈ c.live) (hx : Crosses d (S i))
    (L : Rule (Fin m) n) (K : Family n) (hl : Laminar K) (hd : d ∈ K) :
    Satisfies S c L K ↔ Satisfies S (retire S d c i) L K := by
  simp only [Satisfies,replies,retire,List.forall_mem_cons]
  constructor
  · rintro ⟨h,r,w⟩
    obtain ⟨ha,hb,ho⟩ := h d hd i hi hx
    exact ⟨fun x he j hj => h x he j (Finset.mem_of_mem_erase hj),⟨ho,r⟩,
      fun _ => ha,fun _ => hb,w⟩
  · rintro ⟨h,⟨ho,r⟩,ha,hb,w⟩
    refine ⟨?_,r,w⟩
    intro x he j hj hc
    by_cases eq : j = i
    · subst j
      have hp := ha (hx.1.mono (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left))
      have hq := hb hx.2.1
      have eg : S i ∪ (d \ S i) = d ∪ S i := by
        ext y
        simp only [Finset.mem_union,Finset.mem_sdiff]
        tauto
      have hg : S i ∪ (d \ S i) ∈ K := eg.symm ▸ hp
      obtain ⟨hu,hv⟩ := lemma3_forcing_rule Finset.sdiff_disjoint hc (hl _ hg _ he) (hl _ hq _ he)
      rw [← hu,← hv]
      exact ⟨hg,hq,ho⟩
    · exact h x he j (Finset.mem_erase.mpr ⟨eq,hj⟩) hc

/-- A pass reads the live bit and the three crossing flags, and
forms the two new vectors only on a live crossing. -/
def one (S : Fin m → Rows n) (d : Rows n) (c : Cursor m n) (i : Fin m) : Cost (Cursor m n) :=
  let a := load c.live i
  let h := crosses d (S i)
  let w := a.2+h.2+4
  if a.1 && h.1 then
    let p := join d (S i)
    let q := diff d (S i)
    let b := write c.live i false
    (⟨b.1,p.1::q.1::c.stack,(i,q.1)::c.log⟩,w+p.2+q.2+b.2+12)
  else (c,w)

lemma one_eq (S : Fin m → Rows n) (d : Rows n) (c : Cursor m n) (i : Fin m) :
    (one S d c i).1 = (if i ∈ c.live ∧ Crosses d (S i) then retire S d c i else c) ∧
    (one S d c i).2 ≤ 40+38*n := by
  simp only [one,load,crosses_eq,join_eq,diff_eq,write,Bool.false_eq_true,↓reduceIte,
    Bool.and_eq_true,decide_eq_true_eq,crossCost]
  split <;> exact ⟨rfl,by omega⟩

def scan (S : Fin m → Rows n) (d : Rows n) (c : Cursor m n) :
    List (Fin m) → Cost (Cursor m n)
  | [] => (c,2)
  | x :: xs =>
    let a := scan S d c xs
    let b := one S d a.1 x
    (b.1,a.2+b.2+4)

structure Pass (S : Fin m → Rows n) (d : Rows n) (c r : Cursor m n) (xs : List (Fin m)) :
    Prop where
  conserved : mass r = mass c
  accounted : r.log.length+r.live.card = c.log.length+c.live.card
  subset : r.live ⊆ c.live
  removed : ∀ j ∈ c.live, j ∉ r.live → Crosses d (S j)
  clear : ∀ j ∈ xs, j ∈ r.live → ¬ Crosses d (S j)
  legal : ∀ F, c.live ⊆ F → LegalLog F S c.log → LegalLog F S r.log
  equiv : ∀ L K, Laminar K → d ∈ K → (Satisfies S c L K ↔ Satisfies S r L K)

lemma scan_spec (S : Fin m → Rows n) (d : Rows n) (c : Cursor m n) (xs : List (Fin m)) :
    Pass S d c (scan S d c xs).1 xs ∧ (scan S d c xs).2 ≤ 2+xs.length*(44+38*n) := by
  induction xs with
  | nil =>
    refine ⟨⟨rfl,rfl,Finset.Subset.rfl,fun _ h g => (g h).elim,?_,fun _ _ h => h,
      fun _ _ _ _ => Iff.rfl⟩,by simp [scan]⟩
    simp
  | cons i xs ih =>
    let a := (scan S d c xs).1
    have h : Pass S d c a xs := ih.1
    obtain ⟨he,hw⟩ := one_eq S d a i
    constructor
    · change Pass S d c (one S d a i).1 (i::xs)
      rw [he]
      split
      next hi =>
        have eq := Finset.card_erase_of_mem hi.1
        have hp := Finset.card_pos.mpr (show a.live.Nonempty from ⟨i,hi.1⟩)
        refine ⟨?_,?_,Finset.Subset.trans (Finset.erase_subset _ _) h.subset,?_,?_,?_,?_⟩
        · rw [← h.conserved]
          simp only [retire,mass,List.length_cons]
          omega
        · rw [← h.accounted]
          simp only [retire,List.length_cons]
          omega
        · intro j hj hn
          by_cases e : j = i
          · exact e.symm ▸ hi.2
          · exact h.removed j hj (fun hj' => hn (Finset.mem_erase.mpr ⟨e,hj'⟩))
        · intro j hj hj'
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj'
          exact h.clear j ((List.mem_cons.mp hj).resolve_left hne) hm
        · intro F hs hl p hp'
          rcases List.mem_cons.mp hp' with rfl | hp'
          · exact ⟨hs (h.subset hi.1),Finset.sdiff_disjoint⟩
          · exact h.legal F hs hl p hp'
        · intro L K hl hd
          exact (h.equiv L K hl hd).trans (retire_correct hi.1 hi.2 L K hl hd)
      next hn =>
        refine ⟨h.conserved,h.accounted,h.subset,h.removed,?_,h.legal,h.equiv⟩
        intro j hj hj'
        rcases List.mem_cons.mp hj with rfl | hj
        · exact fun hx => hn ⟨hj',hx⟩
        · exact h.clear _ hj hj'
    · change (scan S d c xs).2 + (one S d a i).2 + 4 ≤ _
      rw [List.length_cons,Nat.succ_mul]
      have := ih.2
      omega

end PersistentPhylogeny.QueueScan
