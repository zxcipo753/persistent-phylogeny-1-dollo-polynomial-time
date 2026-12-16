module

public import PersistentPhylogeny.Decision

@[expose] public section

namespace PersistentPhylogeny.Blocks

open Hereditary Counterexamples

abbrev Colour := Fin 3
abbrev Triple := Bool × Bool × Bool

def three {α : Type} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

def four {α : Type} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

def armsLoss : Colour → Colour → Rows 4 :=
  three (three {2,3} {3} {2}) (three {3} {1,3} {1}) (three {2} {1} {1,2})

theorem arms_ok : ∀ c, Valid threeArmsSupports (armsLoss c) := by decide

theorem arms_count : ∀ c i, (armsLoss c i).card = if c = i then 2 else 1 := by decide

def options {n : ℕ} (s : Rows n) : Family n := (Finset.univ \ s).powerset

lemma options_mem {n : ℕ} {s b : Rows n} (h : Disjoint b s) : b ∈ options s :=
  Finset.mem_powerset.mpr (fun _ hx => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, Finset.disjoint_left.mp h hx⟩)

set_option maxHeartbeats 4000000 in
theorem arms_table (B : Colour → Rows 4) :
    Valid threeArmsSupports B ↔ ∃ c, B = armsLoss c := by
  have table : ∀ a ∈ options (threeArmsSupports 0), ∀ b ∈ options (threeArmsSupports 1),
      PairOK (threeArmsSupports 0) a (threeArmsSupports 1) b →
      ∀ d ∈ options (threeArmsSupports 2),
      PairOK (threeArmsSupports 0) a (threeArmsSupports 2) d →
      PairOK (threeArmsSupports 1) b (threeArmsSupports 2) d →
      ∃ c : Colour, a = armsLoss c 0 ∧ b = armsLoss c 1 ∧ d = armsLoss c 2 := by decide
  constructor
  · intro h
    obtain ⟨c, ha, hb, hd⟩ := table _ (options_mem (h.1 0)) _ (options_mem (h.1 1))
      (h.2 0 1) _ (options_mem (h.1 2)) (h.2 0 2) (h.2 1 2)
    refine ⟨c, ?_⟩
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
  · rintro ⟨c, rfl⟩
    exact arms_ok c

def Project {n m : ℕ} (S : Fin m → Rows n) (p : (Fin m → Rows n) → Triple)
    (x : Triple) : Prop := ∃ B, Valid S B ∧ p B = x

def lossBits (B : Fin 3 → Rows 4) : Triple :=
  (decide (2 ∈ B 0), decide (3 ∈ B 1), decide (1 ∈ B 2))

def gains : Fin 4 → Rows 4 := four {0,1} {0,2} {0,1,2} {0,3}

def inclusionBits (B : Fin 4 → Rows 4) : Triple :=
  let A := fun i => gains i ∪ B i
  (decide (A 0 ⊆ A 1), decide (A 1 ⊆ A 3), decide (A 2 ⊆ A 3))

def negative : Fin 4 → Rows 5 := four {0,1} {0,2} {0,1,2,3} {3,4}

def negativeBits (B : Fin 4 → Rows 5) : Triple :=
  (decide (2 ∈ B 0), decide (3 ∈ B 1), decide (1 ∈ B 3))

def lossPatterns : Finset Triple := {(true,true,false), (false,true,true), (true,false,true)}
def gainPatterns : Finset Triple := {(true,false,false), (false,true,false), (true,true,true)}

theorem loss_projection (x : Triple) :
    Project threeArmsSupports lossBits x ↔ x ∈ lossPatterns := by
  constructor
  · rintro ⟨B, hb, rfl⟩
    obtain ⟨c, rfl⟩ := (arms_table B).mp hb
    fin_cases c <;> decide
  · intro h
    simp only [lossPatterns, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨_, arms_ok 0, rfl⟩
    · exact ⟨_, arms_ok 1, rfl⟩
    · exact ⟨_, arms_ok 2, rfl⟩

/-- Enumeration is restricted to zero sets, with a compatibility check at
each pair. Only ordinary kernel reduction is used for the finite tables. -/
def Table {n : ℕ} (s : Fin 4 → Rows n) (p : (Fin 4 → Rows n) → Triple)
    (t : Triple → Prop) : Prop :=
  ∀ a ∈ options (s 0), ∀ b ∈ options (s 1), PairOK (s 0) a (s 1) b →
  ∀ d ∈ options (s 3), PairOK (s 0) a (s 3) d → PairOK (s 1) b (s 3) d →
  ∀ c ∈ options (s 2), PairOK (s 0) a (s 2) c → PairOK (s 1) b (s 2) c →
  PairOK (s 2) c (s 3) d → t (p (four a b c d))

lemma table_sound {n : ℕ} {s : Fin 4 → Rows n} {p : (Fin 4 → Rows n) → Triple}
    {t : Triple → Prop} (h : Table s p t) {x : Triple} (hp : Project s p x) : t x := by
  obtain ⟨B, hb, rfl⟩ := hp
  have e : four (B 0) (B 1) (B 2) (B 3) = B := by funext i; fin_cases i <;> rfl
  have hh := h _ (options_mem (hb.1 0)) _ (options_mem (hb.1 1)) (hb.2 0 1)
    _ (options_mem (hb.1 3)) (hb.2 0 3) (hb.2 1 3)
    _ (options_mem (hb.1 2)) (hb.2 0 2) (hb.2 1 2) (hb.2 2 3)
  rw [e] at hh
  exact hh

set_option maxHeartbeats 6000000 in
theorem gain_projection (x : Triple) : Project gains inclusionBits x ↔ x ∈ gainPatterns := by
  constructor
  · exact table_sound (t := fun y => y ∈ gainPatterns) (by unfold Table; decide)
  · intro h
    simp only [gainPatterns, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨four {3} {1,3} {3} {1}, by decide, rfl⟩
    · exact ⟨four {2,3} {3} {3} {2}, by decide, rfl⟩
    · exact ⟨four {2} {1} {3} {1,2}, by decide, rfl⟩

set_option maxHeartbeats 12000000 in
theorem negative_projection (x : Triple) :
    Project negative negativeBits x ↔ x ≠ (true,true,true) := by
  constructor
  · exact table_sound (t := fun y => y ≠ (true,true,true)) (by unfold Table; decide)
  · rcases x with ⟨a,b,c⟩
    intro h
    cases a <;> cases b <;> cases c
    · exact ⟨four ∅ {1} {4} ∅, by decide, rfl⟩
    · exact ⟨four ∅ {1} ∅ {0,1,2}, by decide, rfl⟩
    · exact ⟨four {3,4} {1,3,4} {4} ∅, by decide, rfl⟩
    · exact ⟨four {3,4} {1,3,4} {4} {1}, by decide, rfl⟩
    · exact ⟨four {2} ∅ {4} ∅, by decide, rfl⟩
    · exact ⟨four {2} ∅ ∅ {0,1,2}, by decide, rfl⟩
    · exact ⟨four {2,3,4} {3,4} {4} ∅, by decide, rfl⟩
    · exact (h rfl).elim

def coords (x : Fin 3 → Bool) : Triple := (x 0, x 1, x 2)

def Obstruct (p : Triple → Prop) : Prop :=
  ∀ (q : ℕ) (φ : List (Clause2 (3+q))), ¬ ∀ x, Exists2CNFRel 3 q φ x ↔ p (coords x)

lemma maj_obstruction {p : Triple → Prop} (a b c : Fin 3 → Bool)
    (ha : p (coords a)) (hb : p (coords b)) (hc : p (coords c))
    (hn : ¬ p (coords (maj3 a b c))) : Obstruct p := by
  intro q φ he
  exact hn ((he _).mp (exists_2cnf_closed_under_majority φ
    ((he _).mpr ha) ((he _).mpr hb) ((he _).mpr hc)))

theorem obstructions :
    Obstruct (Project threeArmsSupports lossBits) ∧
    Obstruct (Project gains inclusionBits) ∧ Obstruct (Project negative negativeBits) := by
  refine ⟨?_, ?_, ?_⟩
  · apply maj_obstruction (three true true false) (three false true true) (three true false true)
    all_goals rw [loss_projection]; decide
  · apply maj_obstruction (three true false false) (three false true false) (three true true true)
    all_goals rw [gain_projection]; decide
  · apply maj_obstruction (three true true false) (three false true true) (three true false true)
    all_goals rw [negative_projection]; decide

end PersistentPhylogeny.Blocks
