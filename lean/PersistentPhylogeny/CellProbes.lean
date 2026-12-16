module

public import PersistentPhylogeny.Decision

@[expose] public section

namespace PersistentPhylogeny.Probes

open Blocks Counterexamples Hereditary

variable {n m : ℕ}

def small (i : Fin 4) : Rows 5 :=
  if i.val < 3 then fourArmsSupports i else {0}

def smallLoss : Fin 4 → Rows 5
  | 0 => {2,3}
  | 1 => {3}
  | 2 => {2}
  | 3 => ∅

def collapseRow (x : Fin (n+4)) : Fin 5 := ⟨min x.val 4, by omega⟩
def collapseCol (i : Fin (m+3)) : Fin 4 := ⟨min i.val 3, by omega⟩

def base (n m : ℕ) (i : Fin (m+3)) : Rows (n+4) :=
  pull collapseRow (small (collapseCol i))

def extra (p : Fin n × Fin m) : Fin (n+4) × Fin (m+3) :=
  (⟨p.1.val + 4, by omega⟩, ⟨p.2.val + 3, by omega⟩)

def flipped (p : Fin n × Fin m) (i : Fin (m+3)) : Rows (n+4) :=
  if i = (extra p).2 then insert (extra p).1 (base n m i) else base n m i

def row (p : Fin n × Fin m) (r : Fin 5) : Fin (n+4) :=
  if h : r.val < 4 then ⟨r.val, by omega⟩ else (extra p).1

def col (p : Fin n × Fin m) (i : Fin 4) : Fin (m+3) :=
  if h : i.val < 3 then ⟨i.val, by omega⟩ else (extra p).2

lemma row_spec (p : Fin n × Fin m) (r : Fin 5) :
    collapseRow (row p r) = r ∧ (row p r = (extra p).1 ↔ r = 4) := by
  unfold row collapseRow extra
  split
  · refine ⟨Fin.ext (by change min r.val 4 = r.val; omega),
      ⟨fun h => absurd (congrArg Fin.val h) (by change r.val ≠ p.1.val + 4; omega),
       fun h => absurd (congrArg Fin.val h) (by change r.val ≠ 4; omega)⟩⟩
  · refine ⟨Fin.ext (by change min (p.1.val + 4) 4 = r.val; omega),
      ⟨fun _ => Fin.ext (by change r.val = 4; omega), fun _ => rfl⟩⟩

lemma col_spec (p : Fin n × Fin m) (i : Fin 4) :
    collapseCol (col p i) = i ∧ (col p i = (extra p).2 ↔ i = 3) := by
  unfold col collapseCol extra
  split
  · refine ⟨Fin.ext (by change min i.val 3 = i.val; omega),
      ⟨fun h => absurd (congrArg Fin.val h) (by change i.val ≠ p.2.val + 3; omega),
       fun h => absurd (congrArg Fin.val h) (by change i.val ≠ 3; omega)⟩⟩
  · refine ⟨Fin.ext (by change min (p.2.val + 3) 3 = i.val; omega),
      ⟨fun _ => Fin.ext (by change i.val = 3; omega), fun _ => rfl⟩⟩

lemma recovers_arms (p : Fin n × Fin m) :
    (fun i => pull (row p) (flipped p (col p i))) = fourArmsSupports := by
  funext i
  ext r
  rw [mem_pull]
  by_cases hi : i = 3
  · subst hi
    have hc3 : col p 3 = (extra p).2 := (col_spec p 3).2.mpr rfl
    rw [flipped]
    split
    · simp only [Finset.mem_insert, (row_spec p r).2, base, mem_pull,
        (col_spec p 3).1, (row_spec p r).1]
      fin_cases r <;> decide
    · contradiction
  · have hlt : i.val < 3 := by
      have : i.val ≠ 3 := fun he => hi (Fin.ext he)
      omega
    simp only [flipped, mt (col_spec p i).2.mp hi, ↓reduceIte, base, mem_pull,
      (col_spec p i).1, (row_spec p r).1, small, hlt]

lemma base_yes (n m : ℕ) :
    HasZeroRootPersistentTree (n+4) (m+3) (matrixOfSupports (base n m)) :=
  (valid_tree _).mpr ⟨_, (show Valid small smallLoss by decide).pullback
    (collapseRow (n := n)) (collapseCol (m := m))⟩

lemma flipped_no (p : Fin n × Fin m) :
    ¬ HasZeroRootPersistentTree (n+4) (m+3) (matrixOfSupports (flipped p)) := by
  intro h
  obtain ⟨B, hb⟩ := (valid_tree _).mp h
  have hx := hb.pullback (row p) (col p)
  rw [recovers_arms] at hx
  exact four_arms_helly_failure.1 ((valid_tree _).mpr ⟨_, hx⟩)

def Correct (t : Decision (Fin n × Fin m) Bool) : Prop :=
  ∀ M : Fin n → Fin m → Bool, (Decision.run (Function.uncurry M) t).2 = true ↔
    HasZeroRootPersistentTree n m M

theorem rectangle (n m : ℕ) (t : Decision (Fin (n+4) × Fin (m+3)) Bool) (hc : Correct t) :
    n * m ≤ (Decision.run (Function.uncurry (matrixOfSupports (base n m))) t).1.length := by
  have hi : Function.Injective (extra (n := n) (m := m)) := by
    intro x y e
    have e₁ := congrArg (fun z => z.1.val) e
    have e₂ := congrArg (fun z => z.2.val) e
    simp only [extra] at e₁ e₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have he : Fintype.card (Fin n × Fin m) = n * m := by simp
  refine le_trans (le_of_eq he.symm) (Decision.sensitive t _ extra hi
    (fun p => Function.uncurry (matrixOfSupports (flipped p))) ?_ ?_)
  · rintro p ⟨x,i⟩ h
    by_cases hi' : i = (extra p).2
    · have hx : x ≠ (extra p).1 := fun hx => h (Prod.ext hx hi')
      simp [Function.uncurry, matrixOfSupports, flipped, hi', hx]
    · simp [Function.uncurry, matrixOfSupports, flipped, hi']
  · intro p e
    have h := (hc _).mpr (base_yes n m)
    rw [e] at h
    exact flipped_no p ((hc _).mp h)

theorem cell_lower (n m : ℕ) (hn : 5 ≤ n) (hm : 4 ≤ m)
    (t : Decision (Fin n × Fin m) Bool) (hc : Correct t) :
    ∃ M, HasZeroRootPersistentTree n m M ∧
      (n - 4) * (m - 3) ≤ (Decision.run (Function.uncurry M) t).1.length := by
  obtain ⟨a, ha⟩ : ∃ a, n = a + 4 := ⟨n-4, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, m = b + 3 := ⟨m-3, by omega⟩
  subst n
  subst m
  exact ⟨_, base_yes a b, by simpa using rectangle a b t hc⟩

end PersistentPhylogeny.Probes
