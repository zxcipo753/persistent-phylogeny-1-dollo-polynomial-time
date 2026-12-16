module

public import PersistentPhylogeny.Sweeps
public import PersistentPhylogeny.SmallBudget
public import PersistentPhylogeny.Buffered

@[expose] public section

/-! The small-budget algorithm with scan and gate counts. Each candidate
is evaluated against its current component. The second phase constructs
the actual failed-pair clauses in their original order. -/
namespace PersistentPhylogeny.BudgetWork

open Hereditary Sweeps UnitBudget Elimination Counterexamples

variable {n m : ℕ}

def expandStep (E : Family n) (cont : Rows n → Rows n × ℕ) (W : Rows n) : Rows n × ℕ :=
  let a := scan E (fun e => (e ∩ W).Nonempty)
  let V := W ∪ a.1.biUnion id
  if V = W then (W,a.2) else
    let r := cont V
    (r.1,a.2+r.2)

def grow (E : Family n) (k : ℕ) : Rows n → Rows n × ℕ :=
  Nat.rec (motive := fun _ => Rows n → Rows n × ℕ) (fun W => (W,0))
    (fun _ => expandStep E) k

lemma grow_spec (E : Family n) (k : ℕ) (W : Rows n) :
    (grow E k W).1 = growLoop E k W ∧ (grow E k W).2 ≤ k * E.card := by
  induction k generalizing W with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ k ih =>
    change (expandStep E (grow E k) W).1 = growLoop E (k+1) W ∧
      (expandStep E (grow E k) W).2 ≤ _
    rw [growLoop]
    unfold expandStep
    dsimp only
    have hstep : W ∪ (scan E (fun e => Finset.Nonempty (e ∩ W))).1.biUnion id = growStep E W := rfl
    rw [hstep]
    by_cases he : growStep E W = W
    · simp only [he, ↓reduceIte]
      exact ⟨trivial,Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩
    · simp only [he, ↓reduceIte]
      obtain ⟨hv,hc⟩ := ih (growStep E W)
      exact ⟨hv,(Nat.add_le_add (show (scan E _).2 ≤ E.card from le_rfl) hc).trans (by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm])⟩

def trial (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n) (i : Fin m) :
    Bool × ℕ :=
  if S i = ∅ then (true,0) else
    let w := grow (F.image S) (n+1) (S i)
    let c := check (F.erase i) S {w.1,w.1 \ S i} L
    (L i (w.1 \ S i) && c.1,w.2 + c.2 + 1)

def trialCost (n m : ℕ) := (n+1)*m + checkCost n m + 1

lemma trial_spec (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n) (i : Fin m) :
    (trial F S L i).1 = Greedy.test F S L i ∧ (trial F S L i).2 ≤ trialCost n m := by
  unfold trial Greedy.test
  by_cases hi : S i = ∅
  · simp only [hi, ↓reduceIte]
    exact ⟨trivial,Nat.zero_le _⟩
  simp only [hi, ↓reduceIte]
  let w := grow (F.image S) (n+1) (S i)
  obtain ⟨he,hw⟩ := grow_spec (F.image S) (n+1) (S i)
  obtain ⟨ha,hc⟩ := check_spec (F.erase i) S {w.1,w.1 \ S i} L Finset.card_le_two
  refine ⟨?_,Nat.succ_le_succ (Nat.add_le_add (hw.trans
    (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (indices F)))) hc)⟩
  dsimp only [w] at ha
  change (L i (w.1 \ S i) && (check (F.erase i) S {w.1, w.1 \ S i} L).1) = _
  rw [ha, he]
  rfl

def pick (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n) :
    List (Fin m) → Option (Fin m) × ℕ
  | [] => (none,0)
  | i :: xs =>
    if i ∈ F then
      let a := trial F S L i
      if a.1 then (some i,1+a.2) else
        let r := pick F S L xs
        (r.1,1+a.2+r.2)
    else
      let r := pick F S L xs
      (r.1,1+r.2)

def pickCost (n m : ℕ) := 1 + trialCost n m

lemma pick_spec (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n)
    (xs : List (Fin m)) :
    (pick F S L xs).1 = (Greedy.first F S L xs).1 ∧
    (pick F S L xs).2 ≤ xs.length * pickCost n m := by
  induction xs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons i xs ih =>
    have hl : (i :: xs).length * pickCost n m =
        pickCost n m + xs.length * pickCost n m := by
      rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [pick,Greedy.first,hl]
    by_cases hi : i ∈ F
    · simp only [hi, ↓reduceIte]
      obtain ⟨ha,hc⟩ := trial_spec F S L i
      rw [ha]
      have hp : 1 + (trial F S L i).2 ≤ pickCost n m := Nat.add_le_add_left hc 1
      by_cases he : Greedy.test F S L i = true
      · simp only [he, ↓reduceIte]
        exact ⟨trivial,hp.trans (Nat.le_add_right _ _)⟩
      · simp only [he]
        exact ⟨ih.1,Nat.add_le_add hp ih.2⟩
    · simp only [hi, ↓reduceIte]
      exact ⟨ih.1,Nat.add_le_add (Nat.le_add_right _ _) ih.2⟩

def retireStep (S : Fin m → Rows n) (L : Rule (Fin m) n)
    (cont : Finset (Fin m) → Bool × ℕ) (F : Finset (Fin m)) : Bool × ℕ :=
  if F = ∅ then (true,0) else
    let a := pick F S L (List.finRange m)
    match a.1 with
    | none => (false,a.2)
    | some i =>
      let r := cont (F.erase i)
      (r.1,a.2+r.2)

def retireLoop (k : ℕ) (S : Fin m → Rows n) (L : Rule (Fin m) n) : Finset (Fin m) → Bool × ℕ :=
  Nat.rec (motive := fun _ => Finset (Fin m) → Bool × ℕ)
    (fun _ => (false,0)) (fun _ => retireStep S L) k

theorem retire_spec (k : ℕ) (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n) :
    (retireLoop k S L F).1 = (Greedy.loop k S L F).1 ∧
    (retireLoop k S L F).2 ≤ k * (m * pickCost n m) := by
  induction k generalizing F with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ k ih =>
    change (retireStep S L (retireLoop k S L) F).1 =
      (Greedy.step S L (Greedy.loop k S L) F).1 ∧
      (retireStep S L (retireLoop k S L) F).2 ≤ _
    unfold retireStep Greedy.step
    by_cases hf : F = ∅
    · simp only [hf, ↓reduceIte]
      exact ⟨trivial,Nat.zero_le _⟩
    simp only [hf, ↓reduceIte]
    obtain ⟨ha,hc⟩ := pick_spec F S L (List.finRange m)
    rw [List.length_finRange] at hc
    rw [ha,Nat.add_mul,Nat.one_mul,Nat.add_comm (k * _)]
    cases (Greedy.first F S L (List.finRange m)).1 with
    | none => exact ⟨rfl,hc.trans (Nat.le_add_right _ _)⟩
    | some i =>
      obtain ⟨he,hw⟩ := ih (F.erase i)
      exact ⟨he,Nat.add_le_add hc hw⟩

def failed (S : Fin m → Rows n) (g : Graph m) :
    List (Fin m × Fin m) → List (Fin m × Fin m) × ℕ
  | [] => ([],0)
  | p :: ps =>
    let a := check Finset.univ S {S p.1,S p.2} (cap n g 1)
    let r := failed S g ps
    (if !a.1 then p :: r.1 else r.1,a.2+r.2)

lemma failed_spec (S : Fin m → Rows n) (g : Graph m) (xs : List (Fin m × Fin m)) :
    (failed S g xs).1 = xs.filter (fun p => !(passes S g p.1 p.2)) ∧
    (failed S g xs).2 ≤ xs.length * checkCost n m := by
  induction xs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons p ps ih =>
    obtain ⟨he,hc⟩ := check_spec Finset.univ S {S p.1,S p.2} (cap n g 1) Finset.card_le_two
    refine ⟨?_,(Nat.add_le_add hc ih.2).trans
      (by rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm])⟩
    simp only [failed,he,ih.1,List.filter_cons,passes]

def compilePairs (S : Fin m → Rows n) (g : Graph m) : List (Clause2 m) × ℕ :=
  let xs := pairGrid m
  let bad := failed S g xs
  ((xs.filter (fun p => g p.1 p.2)).map (clause true) ++ bad.1.map (clause false),
    xs.length+bad.2)

def pairCost (n m : ℕ) := m*m + m*m*checkCost n m

theorem pairs_spec (S : Fin m → Rows n) (g : Graph m) :
    (compilePairs S g).1 = formula S g ∧ (compilePairs S g).2 ≤ pairCost n m := by
  obtain ⟨he,hc⟩ := failed_spec S g (pairGrid m)
  rw [variables_length] at hc
  unfold compilePairs
  dsimp only
  rw [he,variables_length]
  exact ⟨rfl,Nat.add_le_add le_rfl hc⟩

def runSmall (S : Fin m → Rows n) (g : Graph m) (b : ℕ) : Bool × ℕ :=
  let a := retireLoop (m+1) S (cap n g b) Finset.univ
  if b = 0 then a else
    let f := compilePairs S g
    let r := buffered f.1
    (a.1 && r.1,a.2+f.2+r.2)

def gateCost (m : ℕ) :=
  (m*2)*(m*2)*(6*(2*m*m)+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1)

def totalCost (n m : ℕ) := (m+1)*(m*pickCost n m) + pairCost n m + gateCost m

theorem polynomial_scans (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (hb : b ≤ 1) :
    ((runSmall S g b).1 = true ↔ Shared S g b) ∧
    (runSmall S g b).2 ≤ totalCost n m := by
  obtain ⟨hv,hw⟩ := retire_spec (m+1) Finset.univ S (cap n g b)
  obtain ⟨he,_,hg⟩ := SmallBudget.small_correct S g b hb
  unfold runSmall
  dsimp only
  unfold SmallBudget.decideSmall at he hg
  dsimp only at he hg
  by_cases hz : b = 0
  · subst b
    simp only [↓reduceIte] at he ⊢
    rw [hv]
    refine ⟨he,?_⟩
    exact hw.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · simp only [hz, ↓reduceIte] at he hg ⊢
    obtain ⟨hf,hc⟩ := pairs_spec S g
    rw [hf,hv,buffered_eq]
    exact ⟨he,Nat.add_le_add (Nat.add_le_add hw hc) hg⟩

end PersistentPhylogeny.BudgetWork
