module

public import PersistentPhylogeny.Ordinary
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! Finite implementation of the ordinary retry rule. The inner recursion
checks every permitted order of one signature. The outer recursion retries
the source rows of a component against the same two original edge sets. -/
namespace PersistentPhylogeny.Ordinary

open Hereditary

variable {n : ℕ}

def pieces (E : Family n) : Family n :=
  (E.filter Finset.Nonempty).image (growComponent E)

lemma pieces_eq (E : Family n) : pieces E = activeComponents E := by
  ext W
  constructor
  · intro hW
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hW
    exact growComponent_mem_activeComponents (Finset.mem_filter.mp hs).1
      (Finset.mem_filter.mp hs).2
  · intro hW
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨s,hs,hx⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,x,hx⟩,
      growComponent_eq_componentOf hs hx⟩

abbrev BatchTest (n : ℕ) := Family n → Family n → Bool

def Next (q : Family n) (post f : BatchTest n) (P R : Family n) : Prop :=
  (Disjoint P q → post P R = true) ∧
  ∀ W ∈ pieces (P ∪ R),
    (W ∈ R → f P (R.erase W) = true) ∧
    (W ∈ P → f (P.erase W) R = true) ∧
    ∀ s ∈ P, s ∈ q → s.Nonempty → s ⊆ W → f (P.erase s) (reds R W s) = true

instance nextDec (q : Family n) (post f : BatchTest n) (P R : Family n) :
    Decidable (Next q post f P R) := by
  unfold Next
  infer_instance

def walk (k : ℕ) (q : Family n) (post : BatchTest n) : BatchTest n :=
  Nat.rec (motive := fun _ => BatchTest n) (fun _ _ => false)
    (fun _ f P R => decide (Next q post f P R)) k

lemma on_gain {P : Family n} {s : Rows n} (hs : s ∈ P) (R : Family n) (W : Rows n) :
    2 * (P.erase s).card + (reds R W s).card < 2 * P.card + R.card := by
  have h := Finset.card_erase_add_one hs
  have hi := Finset.card_insert_le (W \ s) R
  unfold reds
  split <;> omega

lemma walk_spec (q : Family n) (post : BatchTest n) (k : ℕ) (P R : Family n)
    (hk : 2 * P.card + R.card < k) :
    walk k q post P R = true ↔ ∀ p r, Trace q P R p r → Disjoint p q → post p r = true := by
  induction k generalizing P R with
  | zero => omega
  | succ k ih =>
    change decide (Next q post (walk k q post) P R) = true ↔ _
    rw [decide_eq_true_eq,Next,pieces_eq]
    constructor
    · rintro ⟨hstop,hstep⟩ p r t hd
      cases t with
      | done => exact hstop hd
      | red hr hw t =>
        have he := Finset.card_erase_add_one hr
        refine (ih _ _ ?_).mp ((hstep _ hw).1 hr) p r t hd
        omega
      | black hp hw t =>
        have he := Finset.card_erase_add_one hp
        refine (ih _ _ ?_).mp ((hstep _ hw).2.1 hp) p r t hd
        omega
      | gain hq hp hn hw hs t =>
        have h := (hstep _ hw).2.2 _ hp hq hn hs
        refine (ih _ _ ?_).mp h p r t hd
        exact Nat.lt_of_lt_of_le (on_gain hp R _) (Nat.le_of_lt_succ hk)
    · intro h
      refine ⟨h _ _ (.done _ _),?_⟩
      intro W hw
      refine ⟨?_,?_,?_⟩
      · intro hr
        have he := Finset.card_erase_add_one hr
        apply (ih P (R.erase W) (by omega)).mpr
        exact fun p r t => h p r (.red hr hw t)
      · intro hp
        have he := Finset.card_erase_add_one hp
        apply (ih (P.erase W) R (by omega)).mpr
        exact fun p r t => h p r (.black hp hw t)
      · intro s hp hq hn hs
        have hl := on_gain hp R W
        apply (ih (P.erase s) (reds R W s) (by omega)).mpr
        exact fun p r t => h p r (.gain hq hp hn hw hs t)

def batches (q : Family n) (post : BatchTest n) (P R : Family n) : Bool :=
  walk (2 * P.card + R.card + 1) q post P R

theorem batches_spec (q : Family n) (post : BatchTest n) (P R : Family n) :
    batches q post P R = true ↔
      ∀ p r, Trace q P R p r → Disjoint p q → post p r = true :=
  walk_spec q post _ P R (Nat.lt_succ_self _)

def skeleton (x : Fin n) (P R : Family n) : Bool :=
  decide (∀ s ∈ P ∪ R, x ∉ s) && decide (∃ B : Rows n → Rows n, (∀ s ∈ P, Disjoint (B s) s) ∧
    Laminar (R ∪ P.image (fun s => s ∪ B s) ∪ P.image B))

lemma skeleton_spec (x : Fin n) (P R : Family n) :
    skeleton x P R = true ↔ Bare P R x ∧ HasRedBlackReduction P R := by
  simp only [skeleton,Bool.and_eq_true,decide_eq_true_eq,corollary6_red_black_reduction,
    Bare,Phi,IsCompletion]

def candidate (P : Family n) (W : Rows n) (x : Fin n) : Bool :=
  let q := ordinarySignature P x
  decide (x ∈ W ∧ q.Nonempty ∧ ∀ y ∈ W, (ordinarySignature P y).Nonempty →
    ordinarySignature P y ⊆ q → ordinarySignature P y = q) &&
    batches q (skeleton x) (maximalSupports P) ∅

theorem candidate_spec (P : Family n) (W : Rows n) (x : Fin n) :
    candidate P W x = true ↔ Safe P W x := by
  simp only [candidate,Bool.and_eq_true,decide_eq_true_eq,batches_spec,skeleton_spec,Safe,
    and_assoc]

def attempt (f : BatchTest n) (P R : Family n) (W : Rows n) : Bool :=
  if W ∈ R then f P (R.erase W) else
  if W ∈ P then f (P.erase W) R else
    let p := restrictEdges P W
    let r := restrictEdges R W
    (List.finRange n).any fun x =>
      candidate p W x && batches (ordinarySignature p x) f p r

def enumerate (k : ℕ) : BatchTest n :=
  Nat.rec (motive := fun _ => BatchTest n) (fun _ _ => false)
    (fun _ f P R => decide (∀ W ∈ pieces (P ∪ R), attempt f P R W = true)) k

theorem enumerate_spec (k : ℕ) (P R : Family n) :
    enumerate k P R = true ↔ retry k P R := by
  induction k generalizing P R with
  | zero => exact iff_of_false Bool.false_ne_true id
  | succ k ih =>
    change decide (∀ W ∈ pieces (P ∪ R), attempt (enumerate k) P R W = true) = true ↔
      stage (retry k) P R
    rw [decide_eq_true_eq,pieces_eq,stage]
    refine forall_congr' fun W => forall_congr' fun _ => ?_
    unfold attempt
    by_cases hr : W ∈ R
    · simp only [hr, ↓reduceIte, ih]
    simp only [hr, ↓reduceIte]
    by_cases hp : W ∈ P
    · simp only [hp, ↓reduceIte, ih]
    simp only [hp, ↓reduceIte]
    simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,candidate_spec,
      batches_spec,ih]

theorem executable_retries (P R : Family n) :
    enumerate (2 * P.card + R.card + 1) P R = true ↔ HasRedBlackReduction P R :=
  (enumerate_spec _ P R).trans (full_retries P R)

end PersistentPhylogeny.Ordinary
