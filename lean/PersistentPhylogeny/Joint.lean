module

public import PersistentPhylogeny.Projections
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace PersistentPhylogeny.Blocks

open Counterexamples Hereditary

variable {α β : Type} [DecidableEq α] [DecidableEq β]

lemma map_nc {f : α → β} (hf : Function.Injective f) {s t : Finset α}
    (h : ¬ Crosses s t) : ¬ Crosses (s.image f) (t.image f) := by
  rcases (not_crosses_iff _ _).mp h with h | h | h
  · exact not_crosses_of_subset (Finset.image_subset_image h)
  · exact not_crosses_of_superset (Finset.image_subset_image h)
  · apply not_crosses_of_disjoint
    rw [Finset.disjoint_left]
    intro y hy hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hz
    exact Finset.disjoint_left.mp h hx (hf he ▸ hz)

omit [DecidableEq α] in
lemma disj_map {f : α → β} (hf : Function.Injective f) {s t : Finset α}
    (h : Disjoint s t) : Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro y hy hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hz
  exact Finset.disjoint_left.mp h hx (hf he ▸ hz)

lemma pair_map {f : α → β} (hf : Function.Injective f) {a b c d : Finset α}
    (h : PairOK a b c d) :
    PairOK (a.image f) (b.image f) (c.image f) (d.image f) := by
  unfold PairOK
  rw [← Finset.image_union, ← Finset.image_union]
  exact ⟨map_nc hf h.1, map_nc hf h.2.1, map_nc hf h.2.2.1, map_nc hf h.2.2.2⟩

omit [DecidableEq α] [DecidableEq β] in
lemma far_nc {γ : Type} [DecidableEq γ] {f : α → γ} {g : β → γ}
    (hne : ∀ x y, f x ≠ g y) (a : Finset α) (b : Finset β) :
    ¬ Crosses (a.image f) (b.image g) := by
  apply not_crosses_of_disjoint
  rw [Finset.disjoint_left]
  intro z hz hw
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,_,he⟩ := Finset.mem_image.mp hw
  exact hne x y he.symm

lemma far_pair {γ : Type} [DecidableEq γ] {f : α → γ} {g : β → γ}
    (hne : ∀ x y, f x ≠ g y) (a b : Finset α) (c d : Finset β) :
    PairOK (a.image f) (b.image f) (c.image g) (d.image g) := by
  unfold PairOK
  rw [← Finset.image_union, ← Finset.image_union]
  exact ⟨far_nc hne _ _, far_nc hne _ _, far_nc hne _ _, far_nc hne _ _⟩

omit [DecidableEq α] in
lemma pull_image [Fintype α] {f : α → β} (hf : Function.Injective f) (s : Finset α) :
    pull f (s.image f) = s := by
  ext x
  rw [mem_pull, Finset.mem_image]
  exact ⟨fun ⟨y,h,e⟩ => hf e ▸ h, fun h => ⟨x,h,rfl⟩⟩

omit [DecidableEq α] in
lemma pull_size [Fintype α] {f : α → β} (hf : Function.Injective f) (s : Finset β) :
    (pull f s).card ≤ s.card := by
  rw [← Finset.card_image_of_injective (pull f s) hf]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact mem_pull.mp hy

lemma local_colour {I R : Type} [DecidableEq R] {S B : I → Finset R}
    (h : Valid S B) {f : Fin 4 → R} (hf : Function.Injective f)
    (g : Colour → I) (he : ∀ a, S (g a) = (threeArmsSupports a).image f) :
    ∃ c, ∀ a, pull f (B (g a)) = armsLoss c a := by
  have hx := h.pullback f g
  have e : (fun a => pull f (S (g a))) = threeArmsSupports := by
    funext a
    rw [he, pull_image hf]
  rw [e] at hx
  obtain ⟨c, hc⟩ := (arms_table _).mp hx
  exact ⟨c, fun a => congrFun hc a⟩

end PersistentPhylogeny.Blocks

namespace PersistentPhylogeny.Joint

open Blocks Counterexamples

abbrev Address (k : ℕ) := Fin k × Colour → ℕ
abbrev Code (k : ℕ) := Fin k → Colour

variable {k : ℕ}

def star (i : Fin k × Colour) : Finset (Fin k × Fin 4) :=
  (threeArmsSupports i.2).image (Prod.mk i.1)

def vector (c : Code k) (i : Fin k × Colour) : ℕ :=
  if c i.1 = i.2 then 2 else 1

def losses (c : Code k) (i : Fin k × Colour) : Finset (Fin k × Fin 4) :=
  (armsLoss (c i.1) i.2).image (Prod.mk i.1)

theorem distinct (k : ℕ) : Function.Injective (star (k := k)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hh : (a, (0 : Fin 4)) ∈ star (a,i) :=
    Finset.mem_image.mpr ⟨0, (show ∀ c : Colour, (0 : Fin 4) ∈ threeArmsSupports c by decide) i, rfl⟩
  rw [h] at hh
  obtain ⟨x,_,he⟩ := Finset.mem_image.mp hh
  have hab : b = a := congrArg Prod.fst he
  subst b
  have hx := congrArg (pull (Prod.mk a)) h
  have hi : Function.Injective (Prod.mk a : Fin 4 → Fin k × Fin 4) :=
    fun _ _ e => congrArg Prod.snd e
  change pull (Prod.mk a) ((threeArmsSupports i).image (Prod.mk a)) =
    pull (Prod.mk a) ((threeArmsSupports j).image (Prod.mk a)) at hx
  rw [pull_image hi, pull_image hi] at hx
  have heq : ∀ u v, threeArmsSupports u = threeArmsSupports v → u = v := by decide
  rw [heq _ _ hx]

theorem realize (c : Code k) : Valid star (losses c) ∧
    (fun i => (losses c i).card) = vector c := by
  have hi : ∀ a : Fin k, Function.Injective (Prod.mk a : Fin 4 → Fin k × Fin 4) :=
    fun _ _ _ e => congrArg Prod.snd e
  refine ⟨⟨fun i => disj_map (hi i.1) ((arms_ok (c i.1)).1 i.2), ?_⟩, ?_⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩
    by_cases hab : a = b
    · subst b
      exact pair_map (hi a) ((arms_ok (c a)).2 i j)
    · unfold star losses
      exact far_pair (fun _ _ h => hab (congrArg Prod.fst h)) _ _ _ _
  · funext i
    simp only [losses,Finset.card_image_of_injective _ (hi i.1),arms_count,vector]

lemma dominate {B : Fin k × Colour → Finset (Fin k × Fin 4)} (h : Valid star B) :
    ∃ c : Code k, ∀ i, vector c i ≤ (B i).card := by
  have hs : ∀ a : Fin k, ∃ d, ∀ i : Colour, pull (Prod.mk a) (B (a,i)) = armsLoss d i :=
    fun a => local_colour h (f := Prod.mk a) (fun _ _ e => congrArg Prod.snd e)
      (Prod.mk a) (fun _ => rfl)
  refine ⟨fun a => Classical.choose (hs a), ?_⟩
  rintro ⟨a,i⟩
  have hl := pull_size (f := (Prod.mk a : Fin 4 → Fin k × Fin 4))
    (fun _ _ e => congrArg Prod.snd e) (B (a,i))
  rw [Classical.choose_spec (hs a) i, arms_count] at hl
  exact hl

theorem antichain {c d : Code k} (h : ∀ i, vector c i ≤ vector d i) : c = d := by
  funext a
  by_contra hn
  have hx := h (a,c a)
  simp [vector, Ne.symm hn] at hx

def Legal (f : Address k → Bool) : Prop :=
  f (fun _ => 0) = true ∧ ∀ x y, (∀ i, x i ≤ y i) → f y = true → f x = true

def Solves (f : Address k → Bool) : Prop :=
  ∃ B, Valid star B ∧ f (fun i => (B i).card) = true

/-- The complement of the upward closure of the attainable minima. -/
noncomputable def base (x : Address k) : Bool := by
  classical
  exact decide (¬ ∃ c : Code k, ∀ i, vector c i ≤ x i)

noncomputable def plus (c : Code k) (x : Address k) : Bool := by
  classical
  exact if x = vector c then true else base x

lemma base_iff (x : Address k) :
    base x = true ↔ ¬ ∃ c : Code k, ∀ i, vector c i ≤ x i := by
  classical
  unfold base
  exact decide_eq_true_iff

lemma legal_base (hk : 0 < k) : Legal (base (k := k)) := by
  constructor
  · rw [base_iff]
    rintro ⟨c,h⟩
    have h0 := h (⟨0,hk⟩,0)
    unfold vector at h0
    split at h0 <;> omega
  · intro x y hxy hy
    rw [base_iff] at hy ⊢
    exact fun ⟨c,h⟩ => hy ⟨c,fun i => (h i).trans (hxy i)⟩

lemma legal_plus (hk : 0 < k) (c : Code k) : Legal (plus c) := by
  classical
  constructor
  · unfold plus
    split
    · rfl
    · exact (legal_base hk).1
  intro x y hxy hy
  unfold plus at hy ⊢
  split
  · rfl
  next hx =>
    split at hy
    next he =>
      subst y
      rw [base_iff]
      rintro ⟨d,hd⟩
      have hdc : d = c := antichain (fun i => (hd i).trans (hxy i))
      subst d
      exact hx (funext fun i => Nat.le_antisymm (hxy i) (hd i))
    next => exact (legal_base hk).2 x y hxy hy

theorem adversary (k : ℕ) (hk : 0 < k) (t : Decision (Address k) Bool)
    (hc : ∀ f, Legal f → ((Decision.run f t).2 = true ↔ Solves f)) :
    ∃ f : Address k → Bool, Legal f ∧ ¬ Solves f ∧ 3^k ≤ (Decision.run f t).1.length := by
  classical
  have hn : ¬ Solves (base (k := k)) := by
    rintro ⟨B,h,ht⟩
    exact (base_iff _).mp ht (dominate h)
  have hi : Function.Injective (vector (k := k)) := by
    intro c d h
    exact antichain (fun i => le_of_eq (congrFun h i))
  have he : Fintype.card (Code k) = 3^k := by simp [Code, Colour]
  refine ⟨base, legal_base hk, hn, le_trans (le_of_eq he.symm)
    (Decision.sensitive t base vector hi plus ?_ ?_)⟩
  · intro c x h
    simp [plus, h]
  · intro c h
    have hp : Solves (plus c) := by
      refine ⟨losses c, (realize c).1, ?_⟩
      rw [(realize c).2]
      simp [plus]
    have hy := (hc _ (legal_plus hk c)).mpr hp
    rw [← h] at hy
    exact hn ((hc _ (legal_base hk)).mp hy)

end PersistentPhylogeny.Joint
