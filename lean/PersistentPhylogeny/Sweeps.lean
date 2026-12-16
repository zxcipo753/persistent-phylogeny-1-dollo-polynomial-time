module

public import PersistentPhylogeny.Greedy

@[expose] public section

/-! Count predicate evaluations on the finite sets actually scanned by
component growth, simultaneous forcing, compatibility and indexed cap
checks. In particular the last failed sweep can be much larger than a
laminar family. Its cost uses the size before the compatibility test. -/
namespace PersistentPhylogeny.Sweeps

open Hereditary

variable {n m : ℕ}

def scan {α : Type} (X : Finset α) (p : α → Prop) [DecidablePred p] : Finset α × ℕ :=
  (X.filter p,X.card)

def conflicts (H : Family n) :=
  scan (H ×ˢ H) (fun p => Crosses p.1 p.2)

lemma no_conflicts (H : Family n) : (conflicts H).1 = ∅ ↔ Laminar H := by
  constructor
  · intro h A hA B hB hx
    have hm : (A,B) ∈ (conflicts H).1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA,hB⟩,hx⟩
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨A,B⟩ hab
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact h A ha B hb hx

def widen (F H : Family n) : Family n × ℕ :=
  let a := scan (H ×ˢ F) (fun p => Crosses p.1 p.2)
  (H ∪ a.1.biUnion (fun p => {p.1 ∪ p.2,p.1 \ p.2}),a.2)

lemma widen_eq (F H : Family n) :
    (widen F H).1 = H ∪ forcedSets F H ∧ (widen F H).2 = H.card * F.card :=
  ⟨rfl,Finset.card_product H F⟩

def width (n m : ℕ) := 2*n + (2*n*m + 2*n*m)

lemma widen_le (F H : Family n) (hf : F.card ≤ m) (hh : H.card ≤ 2*n) :
    (widen F H).1.card ≤ width n m := by
  let P := H ×ˢ F
  have hp : P.card ≤ 2*n*m := (Finset.card_product _ _).trans_le (Nat.mul_le_mul hh hf)
  have hs : forcedSets F H ⊆
      P.image (fun p => p.1 ∪ p.2) ∪ P.image (fun p => p.1 \ p.2) := by
    intro X hx
    obtain ⟨d,hd,s,hs,_,he⟩ := mem_forcedSets_iff.mp hx
    have hi : (d,s) ∈ P := Finset.mem_product.mpr ⟨hd,hs⟩
    rcases he with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hi,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hi,rfl⟩)
  rw [(widen_eq F H).1]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hh
    ((Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans hp) (Finset.card_image_le.trans hp)))))

def roundCost (n m : ℕ) := 2*n*m + width n m * width n m

def sweepStep (F : Family n) (cont : Family n → Option (Family n) × ℕ)
    (H : Family n) : Option (Family n) × ℕ :=
  let a := widen F H
  let b := conflicts a.1
  let k := a.2 + b.2
  if b.1 = ∅ then
    if a.1 = H then (some H,k) else
      let r := cont a.1
      (r.1,k+r.2)
  else (none,k)

def sweeps (F : Family n) (k : ℕ) : Family n → Option (Family n) × ℕ :=
  Nat.rec (motive := fun _ => Family n → Option (Family n) × ℕ)
    (fun H => (some H,0)) (fun _ => sweepStep F) k

lemma round_le (F H : Family n) (hf : F.card ≤ m) (hh : H.card ≤ 2*n) :
    (widen F H).2 + (conflicts (widen F H).1).2 ≤ roundCost n m := by
  have hw := widen_le F H hf hh
  exact Nat.add_le_add ((widen_eq F H).2.trans_le (Nat.mul_le_mul hh hf))
    ((Finset.card_product _ _).trans_le (Nat.mul_le_mul hw hw))

theorem sweeps_spec (F H : Family n) (k : ℕ) (hf : F.card ≤ m)
    (hl : Laminar H) (hn : ∀ d ∈ H, d.Nonempty) :
    (sweeps F k H).1 = closeLoop F k H ∧ (sweeps F k H).2 ≤ k * roundCost n m := by
  induction k generalizing H with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ k ih =>
    have hcard := card_laminar_fin_le H hl hn
    have hc := round_le F H hf (by omega)
    have hb : roundCost n m ≤ (k+1)*roundCost n m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    change (sweepStep F (sweeps F k) H).1 = closeLoop F (k+1) H ∧
      (sweepStep F (sweeps F k) H).2 ≤ _
    rw [closeLoop]
    unfold sweepStep
    dsimp only
    rw [← (widen_eq F H).1]
    by_cases hx : (conflicts (widen F H).1).1 = ∅
    · have hgood := (no_conflicts _).mp hx
      simp only [hx, hgood, ↓reduceIte]
      by_cases he : (widen F H).1 = H
      · simp only [he, ↓reduceIte]
        rw [he] at hc
        exact ⟨trivial,hc.trans hb⟩
      simp only [he, ↓reduceIte]
      have hn' : ∀ d ∈ (widen F H).1, d.Nonempty := by
        rw [(widen_eq F H).1]
        intro d hd
        exact (Finset.mem_union.mp hd).elim (hn d) forcedSets_nonempty
      obtain ⟨hv,hw⟩ := ih _ hgood hn'
      exact ⟨hv,(Nat.add_le_add hc hw).trans
        (by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm])⟩
    · simp only [hx, mt (no_conflicts _).mpr hx, ↓reduceIte]
      exact ⟨trivial,hc.trans hb⟩

def structural (F Q : Family n) : Option (Family n) × ℕ :=
  let h := scan Q Finset.Nonempty
  let b := conflicts h.1
  if b.1 = ∅ then
    let r := sweeps F (2*n+1) h.1
    (r.1,h.2+b.2+r.2)
  else (none,h.2+b.2)

def structuralCost (n m : ℕ) := 2 + 2*2 + (2*n+1)*roundCost n m

lemma structural_spec (F Q : Family n) (hf : F.card ≤ m) (hq : Q.card ≤ 2) :
    (structural F Q).1 = close F Q ∧ (structural F Q).2 ≤ structuralCost n m := by
  let H := (scan Q Finset.Nonempty).1
  have hs : H.card ≤ 2 := (Finset.card_filter_le _ _).trans hq
  have hb : (scan Q Finset.Nonempty).2 + (conflicts H).2 ≤ 2 + 2*2 :=
    Nat.add_le_add hq ((Finset.card_product _ _).trans_le (Nat.mul_le_mul hs hs))
  unfold structural close
  dsimp only
  by_cases he : (conflicts H).1 = ∅
  · have hl := (no_conflicts _).mp he
    obtain ⟨hv,hw⟩ := sweeps_spec F H (2*n+1) hf hl (fun _ hd => (Finset.mem_filter.mp hd).2)
    have hH : Q.filter Finset.Nonempty = H := rfl
    rw [hH]
    dsimp only [H] at he
    simp only [he, hl, ↓reduceIte]
    exact ⟨hv,Nat.add_le_add hb hw⟩
  · have hH : Q.filter Finset.Nonempty = H := rfl
    rw [hH]
    have hnl : ¬ Laminar H := mt (no_conflicts _).mpr he
    dsimp only [H] at he
    simp only [he, hnl, ↓reduceIte]
    exact ⟨trivial,hb.trans (Nat.le_add_right _ _)⟩

def rejected (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n) (H : Family n) :=
  scan (H ×ˢ F) (fun p => Crosses p.1 (S p.2) ∧ L p.2 (p.1 \ S p.2) ≠ true)

lemma rejected_eq (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n) (H : Family n) :
    (rejected F S L H).1 = ∅ ↔ ∀ d ∈ H, ∀ i ∈ F, Crosses d (S i) → L i (d \ S i) = true := by
  constructor
  · intro h d hd i hi hx
    by_contra hn
    have hm : (d,i) ∈ (rejected F S L H).1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd,hi⟩,hx,hn⟩
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨d,i⟩ hp
    obtain ⟨hdi,hx,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hd,hi⟩ := Finset.mem_product.mp hdi
    exact hn (h d hd i hi hx)

def check (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) (L : Rule (Fin m) n) :
    Bool × ℕ :=
  let r := structural (F.image S) Q
  match r.1 with
  | none => (false,r.2)
  | some H =>
    let z := rejected F S L H
    (decide (z.1 = ∅),r.2+z.2)

def checkCost (n m : ℕ) := structuralCost n m + 2*n*m

lemma indices (F : Finset (Fin m)) : F.card ≤ m := by
  simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ F)

theorem check_spec (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n)
    (L : Rule (Fin m) n) (hq : Q.card ≤ 2) :
    (check F S Q L).1 = (checkedClose F S Q L).isSome ∧
      (check F S Q L).2 ≤ checkCost n m := by
  have hf := indices F
  obtain ⟨he,hc⟩ := structural_spec (F.image S) Q (Finset.card_image_le.trans hf) hq
  unfold check checkedClose
  dsimp only
  rw [he]
  cases h : close (F.image S) Q with
  | none => exact ⟨rfl,hc.trans (Nat.le_add_right _ _)⟩
  | some H =>
    obtain ⟨_,hl,hn,_⟩ := close_some_spec h
    have hh : H.card ≤ 2*n := (card_laminar_fin_le H hl hn).trans (Nat.sub_le _ _)
    refine ⟨?_,Nat.add_le_add hc ((Finset.card_product _ _).trans_le (Nat.mul_le_mul hh hf))⟩
    rw [Option.isSome_filter,Option.any_some,decide_eq_decide]
    exact rejected_eq F S L H

end PersistentPhylogeny.Sweeps
