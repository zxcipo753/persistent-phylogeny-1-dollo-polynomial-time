module

public import PersistentPhylogeny.Hereditary
public import PersistentPhylogeny.Counterexamples
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace PersistentPhylogeny

/-- Each internal node performs one Boolean probe. An arbitrary continuation
on each answer allows repeats, adaptive addresses and early termination. -/
inductive Decision (X Y : Type) where
  | stop : Y → Decision X Y
  | ask : X → (Bool → Decision X Y) → Decision X Y

namespace Decision

variable {X Y : Type}

def run (f : X → Bool) : Decision X Y → List X × Y
  | .stop y => ([], y)
  | .ask x k =>
    let r := run f (k (f x))
    (x :: r.1, r.2)

theorem agree (t : Decision X Y) (f g : X → Bool)
    (h : ∀ x ∈ (run f t).1, f x = g x) : run f t = run g t := by
  induction t with
  | stop => rfl
  | ask x k ih =>
    have he : f x = g x := h x (by simp [run])
    have ht := ih (f x) (fun a ha => h a (by simp [run, ha]))
    simp only [run, ← he, ht]

theorem sensitive {I : Type} [Fintype I] (t : Decision X Y) (f : X → Bool)
    (q : I → X) (hq : Function.Injective q) (g : I → X → Bool)
    (same : ∀ i x, x ≠ q i → f x = g i x)
    (opposite : ∀ i, (run f t).2 ≠ (run (g i) t).2) :
    Fintype.card I ≤ (run f t).1.length := by
  classical
  have hs : Finset.univ.image q ⊆ (run f t).1.toFinset := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    apply List.mem_toFinset.mpr
    by_contra h
    exact opposite i (congrArg Prod.snd (agree t f (g i)
      (fun x hx => same i x (fun e => h (e ▸ hx)))))
  have le := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hq, Finset.card_univ] at le
  exact le.trans (List.toFinset_card_le _)

end Decision

namespace Hereditary

variable {m : ℕ}

def anchor (i : Fin (m+1)) : Rows 3 := if i.val = 0 then {1,2} else {0,1}

def allow3 (x : Fin (m+1) × Rows 3) : Bool :=
  decide (x.2 = ∅ ∨ x.1.val ≠ 0 ∧ x.2 = {2})

def deny3 (j : Fin m) (x : Fin (m+1) × Rows 3) : Bool :=
  if x = (j.succ, {2}) then false else allow3 x

lemma small_down (p : Fin (m+1) → Bool) :
    Downward Finset.univ (fun i (b : Rows 3) => decide (b = ∅ ∨ p i = true ∧ b = {2})) := by
  intro i _
  refine ⟨by simp, ?_⟩
  intro a b hab hb
  have h := of_decide_eq_true hb
  apply decide_eq_true
  by_cases he : a = ∅
  · exact Or.inl he
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
  rcases h with rfl | ⟨hp, rfl⟩
  · exact (Finset.notMem_empty x (hab hx)).elim
  · exact Or.inr ⟨hp, Finset.Subset.antisymm hab
      (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (hab hx)) ▸ hx))⟩

lemma allow3_down (m : ℕ) : Downward Finset.univ (Function.curry (allow3 (m := m))) := by
  have e : Function.curry (allow3 (m := m)) =
      fun i (b : Rows 3) => decide (b = ∅ ∨ decide (i.val ≠ 0) = true ∧ b = {2}) := by
    funext i b
    simp [Function.curry, allow3]
  rw [e]
  exact small_down _

lemma deny3_down (j : Fin m) : Downward Finset.univ (Function.curry (deny3 j)) := by
  intro i hi
  constructor
  · simp [Function.curry, deny3, allow3]
  intro a b hab hb
  have hb' : allow3 (i, b) = true := by
    by_cases he : (i, b) = (j.succ, ({2} : Rows 3)) <;>
      simp only [Function.curry, deny3, he, ↓reduceIte] at hb
    · contradiction
    · exact hb
  have ha : allow3 (i, a) = true := (allow3_down m i hi).2 _ _ hab hb'
  change deny3 j (i, a) = true
  unfold deny3
  split
  next he =>
    obtain ⟨hi', ha'⟩ := Prod.mk.inj he
    have he' : b = {2} := by
      rw [ha'] at hab
      rcases of_decide_eq_true hb' with h | h
      · change b = ∅ at h
        rw [h] at hab
        exact absurd hab (by decide)
      · exact h.2
    simp [Function.curry, deny3, hi', he'] at hb
  next => exact ha

lemma allow3_yes (m : ℕ) :
    Feasible Finset.univ (anchor (m := m)) ∅ (Function.curry allow3) := by
  let b : Fin (m+1) → Rows 3 := fun i => if i.val = 0 then ∅ else {2}
  have hl : Laminar ({∅, {1,2}, {0,1,2}, {2}} : Family 3) := by decide
  refine ⟨b, ?_, hl.mono (events_le (Finset.empty_subset _) ?_ ?_)⟩
  · intro i _
    by_cases h : i.val = 0
    · have hi : i = 0 := Fin.ext h
      simp [b, anchor, Function.curry, allow3, hi]
    · constructor
      · simp only [b, anchor, h, ↓reduceIte]
        decide
      · simp [b, Function.curry, allow3, h]
  · intro i _
    by_cases h : i.val = 0 <;> simp only [anchor, b, h, ↓reduceIte] <;> decide
  · intro i _
    by_cases h : i.val = 0 <;> simp only [b, h, ↓reduceIte] <;> simp

lemma deny3_no (j : Fin m) :
    ¬ Feasible Finset.univ anchor ∅ (Function.curry (deny3 j)) := by
  rintro ⟨b, w⟩
  have hz : b 0 = ∅ := by
    have h0 := (w.1 0 (Finset.mem_univ _)).2
    simp [Function.curry, deny3, allow3] at h0
    exact h0.2
  have hd : ({1,2} : Rows 3) ∈ events Finset.univ anchor b ∅ := by
    have h : anchor 0 ∪ b 0 ∈ events Finset.univ anchor b ∅ := mem_gain (Finset.mem_univ _)
    rw [hz, Finset.union_empty] at h
    exact h
  have hs : anchor j.succ = {0,1} := by simp [anchor]
  have he := (forcing w hd (Finset.mem_univ j.succ) (by rw [hs]; decide)).2
  have hb : b j.succ = {2} := he.trans (by rw [hs]; decide)
  have ht := (w.1 j.succ (Finset.mem_univ _)).2
  simp [Function.curry, deny3, hb] at ht

/-- All m variable copies are queried on the same feasible input of width m+1. -/
theorem three_row_lower (m : ℕ) (t : Decision (Fin (m+1) × Rows 3) Bool)
    (correct : ∀ f, Downward Finset.univ (Function.curry f) →
      ((Decision.run f t).2 = true ↔ Feasible Finset.univ anchor ∅ (Function.curry f))) :
    m ≤ (Decision.run allow3 t).1.length := by
  have hin : Function.Injective (fun j : Fin m => (j.succ, ({2} : Rows 3))) := by
    intro i j e
    have h : i.succ = j.succ := congrArg Prod.fst e
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
  refine le_trans (le_of_eq (Fintype.card_fin m).symm) ?_
  apply Decision.sensitive t allow3 _ hin deny3
  · intro i x h
    simp [deny3, h]
  · intro i e
    have hy := (correct _ (allow3_down m)).mpr (allow3_yes m)
    rw [e] at hy
    exact deny3_no i ((correct _ (deny3_down i)).mp hy)

end Hereditary

/-! A common pullback operation for row restrictions, changes of names,
and repeated observations. It does not require the row map to be injective. -/
namespace Blocks
open Hereditary Counterexamples

variable {α β ι κ : Type} [DecidableEq α] [Fintype β]

def pull (f : β → α) (s : Finset α) : Finset β := Finset.univ.filter (fun x => f x ∈ s)

@[simp] lemma mem_pull {f : β → α} {s : Finset α} {x : β} :
    x ∈ pull f s ↔ f x ∈ s := by simp [pull]

variable [DecidableEq β]

lemma pull_union (f : β → α) (s t : Finset α) :
    pull f (s ∪ t) = pull f s ∪ pull f t := by ext x; simp

lemma pull_nc (f : β → α) {s t : Finset α} (h : ¬ Crosses s t) :
    ¬ Crosses (pull f s) (pull f t) := by
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
  apply h
  exact ⟨⟨f x, by simpa using hx⟩, ⟨f y, by simpa using hy⟩, ⟨f z, by simpa using hz⟩⟩

def PairOK (s b t c : Finset α) : Prop :=
  ¬ Crosses (s ∪ b) (t ∪ c) ∧ ¬ Crosses (s ∪ b) c ∧
  ¬ Crosses b (t ∪ c) ∧ ¬ Crosses b c

instance pairDec (s b t c : Finset α) : Decidable (PairOK s b t c) := by
  unfold PairOK
  infer_instance

def Valid (S B : ι → Finset α) : Prop :=
  (∀ i, Disjoint (B i) (S i)) ∧ ∀ i j, PairOK (S i) (B i) (S j) (B j)

instance validDec [Fintype ι] (S B : ι → Finset α) : Decidable (Valid S B) := by
  unfold Valid
  infer_instance

lemma Valid.pullback {S B : ι → Finset α} (h : Valid S B) (f : β → α) (g : κ → ι) :
    Valid (fun i => pull f (S (g i))) (fun i => pull f (B (g i))) := by
  constructor
  · intro i
    rw [Finset.disjoint_left]
    exact fun ⦃_⦄ hx hy => Finset.disjoint_left.mp (h.1 (g i)) (mem_pull.mp hx) (mem_pull.mp hy)
  · intro i j
    unfold PairOK
    rw [← pull_union, ← pull_union]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2 (g i) (g j)
    exact ⟨pull_nc f h₁, pull_nc f h₂, pull_nc f h₃, pull_nc f h₄⟩

lemma valid_iff [Fintype ι] (S B : ι → Finset α) :
    Valid S B ↔ (∀ i, Disjoint (B i) (S i)) ∧
      Laminar (Finset.univ.image (fun i => S i ∪ B i) ∪ Finset.univ.image B) := by
  let K := Finset.univ.image (fun i => S i ∪ B i) ∪ Finset.univ.image B
  have a : ∀ i, S i ∪ B i ∈ K :=
    fun i => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have b : ∀ i, B i ∈ K :=
    fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  constructor
  · rintro ⟨hd, hp⟩
    refine ⟨hd, ?_⟩
    intro X hx Y hy
    simp only [Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;>
      rcases hy with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact (hp i j).1
    · exact (hp i j).2.1
    · exact (hp i j).2.2.1
    · exact (hp i j).2.2.2
  · rintro ⟨hd, h⟩
    exact ⟨hd, fun i j => ⟨h _ (a i) _ (a j), h _ (a i) _ (b j),
      h _ (b i) _ (a j), h _ (b i) _ (b j)⟩⟩

lemma valid_tree {n m : ℕ} (S : Fin m → Rows n) :
    HasZeroRootPersistentTree n m (matrixOfSupports S) ↔ ∃ B, Valid S B := by
  constructor
  · intro h
    rw [lemma2_zero_root] at h
    have e : support (matrixOfSupports S) = S := funext (support_matrixOfSupports S)
    rw [e] at h
    obtain ⟨B, hd, hl⟩ := h
    let b := fun i => B (S i)
    have hi : ∀ i, S i ∈ Finset.univ.image S :=
      fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    let K := (∅ : Family n) ∪ (Finset.univ.image S).image (fun s => s ∪ B s) ∪
        (Finset.univ.image S).image B
    have a : ∀ i, S i ∪ b i ∈ K :=
      fun i => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨S i, hi i, rfl⟩))
    have c : ∀ i, b i ∈ K :=
      fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S i, hi i, rfl⟩)
    exact ⟨b, fun i => hd _ (hi i), fun i j =>
      ⟨hl _ (a i) _ (a j), hl _ (a i) _ (c j), hl _ (c i) _ (a j), hl _ (c i) _ (c j)⟩⟩
  · rintro ⟨B, hb⟩
    exact hasZeroRoot_of_explicit_losses S B hb.1 ((valid_iff S B).mp hb).2

end Blocks
end PersistentPhylogeny
