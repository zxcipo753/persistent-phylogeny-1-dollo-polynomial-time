module

public import PersistentPhylogeny.UnitBudget

@[expose] public section

/-! Boolean variable elimination by binary resolution. A layer materializes
a dense table. Each read refers to the preceding layer. -/
namespace PersistentPhylogeny.Elimination

open Counterexamples UnitBudget

abbrev Value (m : ℕ) := Fin m × Bool
abbrev Address (m : ℕ) := Value m × Value m
abbrev Table (m : ℕ) := Address m → Bool

variable {m : ℕ}

inductive Gate (m : ℕ) where
  | bit : Bool → Gate m
  | read : Value m → Value m → Gate m
  | both : Gate m → Gate m → Gate m
  | either : Gate m → Gate m → Gate m

def Gate.execute (t : Table m) : Gate m → Bool × ℕ
  | .bit b => (b,1)
  | .read a b => (t (a,b),1)
  | .both l r =>
    let x := l.execute t
    let y := r.execute t
    (x.1 && y.1, x.2 + y.2 + 1)
  | .either l r =>
    let x := l.execute t
    let y := r.execute t
    (x.1 || y.1, x.2 + y.2 + 1)

def materialize (t : Table m) (layer : Address m → Gate m) : Table m × ℕ :=
  (fun a => ((layer a).execute t).1, ∑ a, ((layer a).execute t).2)

def fits (i : Fin m) (v : Bool) (a : Value m) : Gate m :=
  .both (.read (i,v) (i,v))
    (.either (.bit (decide (a.1 = i))) (.both (.read (i,v) a) (.read a (i,v))))

def eliminate (i : Fin m) (p : Address m) : Gate m :=
  .both (.either (.bit (decide (p.1.1 = i ∨ p.2.1 = i))) (.read p.1 p.2))
    (.either (fits i true p.1) (fits i false p.2))

def clauseGate (c : Clause2 m) (p : Address m) : Gate m :=
  .either (.bit (decide (c.l₁.var ≠ p.1.1 ∨ c.l₂.var ≠ p.2.1)))
    (.either (.bit (decide (c.l₁.pos = p.1.2))) (.bit (decide (c.l₂.pos = p.2.2))))

def compile (φ : List (Clause2 m)) (p : Address m) : Gate m :=
  φ.foldr (fun c g => .both (clauseGate c p) g) (.bit true)

def initial (φ : List (Clause2 m)) := materialize (fun _ => false) (compile φ)

def Models (t : Table m) (z : Fin m → Bool) : Prop :=
  ∀ i j, t ((i,z i),(j,z j)) = true

def Possible (t : Table m) : Prop := ∃ z, Models t z

lemma compile_iff (φ : List (Clause2 m)) (p : Address m) :
    (initial φ).1 p = true ↔
    ∀ c ∈ φ, c.l₁.var = p.1.1 → c.l₂.var = p.2.1 →
      c.l₁.pos = p.1.2 ∨ c.l₂.pos = p.2.2 := by
  induction φ with
  | nil => simp [initial,materialize,compile,Gate.execute]
  | cons c φ ih =>
    change (((clauseGate c p).execute (fun _ => false)).1 && (initial φ).1 p) = true ↔ _
    rw [Bool.and_eq_true,ih,List.forall_mem_cons]
    simp only [clauseGate,Gate.execute,Bool.or_eq_true,decide_eq_true_eq]
    tauto

lemma lit_true (l : Lit m) (z : Fin m → Bool) : l.eval z = true ↔ l.pos = z l.var := by
  unfold Lit.eval
  cases l.pos <;> cases z l.var <;> decide

theorem compile_correct (φ : List (Clause2 m)) : Possible (initial φ).1 ↔ SAT φ := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    intro c hc
    rw [Clause2.eval,Bool.or_eq_true,lit_true,lit_true]
    exact (compile_iff φ _).mp (h c.l₁.var c.l₂.var) c hc rfl rfl
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    intro i j
    apply (compile_iff φ _).mpr
    intro c hc h₁ h₂
    have hh := h c hc
    rw [Clause2.eval,Bool.or_eq_true,lit_true,lit_true,h₁,h₂] at hh
    exact hh

def Fits (t : Table m) (i : Fin m) (v : Bool) (z : Fin m → Bool) (j : Fin m) : Prop :=
  t ((i,v),(i,v)) = true ∧
    (j = i ∨ t ((i,v),(j,z j)) = true ∧ t ((j,z j),(i,v)) = true)

lemma layer_iff (t : Table m) (i : Fin m) (z : Fin m → Bool) (a b : Fin m) :
    (materialize t (eliminate i)).1 ((a,z a),(b,z b)) = true ↔
      ((a = i ∨ b = i) ∨ t ((a,z a),(b,z b)) = true) ∧
      (Fits t i true z a ∨ Fits t i false z b) := by
  simp only [materialize,eliminate,Gate.execute,fits,Fits,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq]

lemma extend (t : Table m) (i : Fin m) (z : Fin m → Bool)
    (h : Models (materialize t (eliminate i)).1 z)
    (v : Bool) (hv : ∀ a, Fits t i v z a) : Possible t := by
  refine ⟨fun a => if a = i then v else z a, ?_⟩
  intro a b
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · subst b
      simp only [↓reduceIte]
      exact (hv i).1
    · simp only [↓reduceIte, hb]
      exact ((hv b).2.resolve_left hb).1
  · by_cases hb : b = i
    · subst b
      simp only [ha, ↓reduceIte]
      exact ((hv a).2.resolve_left ha).2
    · simp only [ha, hb, ↓reduceIte]
      exact ((layer_iff t i z a b).mp (h a b)).1.resolve_left (by tauto)

theorem eliminate_iff (t : Table m) (i : Fin m) :
    Possible (materialize t (eliminate i)).1 ↔ Possible t := by
  constructor
  · rintro ⟨z,h⟩
    by_cases ha : ∃ a, ¬ Fits t i true z a
    · obtain ⟨a,hn⟩ := ha
      exact extend t i z h false (fun b => ((layer_iff t i z a b).mp (h a b)).2.resolve_left hn)
    · exact extend t i z h true (fun a => Classical.byContradiction (fun hn => ha ⟨a,hn⟩))
  · rintro ⟨z,h⟩
    have hf : ∀ a, Fits t i (z i) z a :=
      fun a => ⟨h i i,Or.inr ⟨h i a,h a i⟩⟩
    refine ⟨z,?_⟩
    intro a b
    apply (layer_iff t i z a b).mpr
    refine ⟨Or.inr (h a b),?_⟩
    cases he : z i
    · exact Or.inr (he ▸ hf b)
    · exact Or.inl (he ▸ hf a)

/-- A variable absent from a table can be assigned either bit. -/
def Ignores (t : Table m) (j : Fin m) : Prop :=
  ∀ a b : Value m, ∀ v, (a.1 = j →
    t (a,b) = t ((j,v),b) ∧ t (b,a) = t (b,(j,v)))

lemma ignored_pivot (t : Table m) (i : Fin m) : Ignores (materialize t (eliminate i)).1 i := by
  rintro ⟨a,x⟩ b v h
  change a = i at h
  subst a
  simp [materialize,eliminate,fits,Gate.execute]

lemma still_ignored {t : Table m} {j : Fin m} (h : Ignores t j) (i : Fin m) :
    Ignores (materialize t (eliminate i)).1 j := by
  rintro ⟨a,x⟩ b v he
  change a = j at he
  subst a
  obtain ⟨h₁,h₂⟩ := h (j,x) b v rfl
  obtain ⟨h₃,h₄⟩ := h (j,x) (i,true) v rfl
  obtain ⟨h₅,h₆⟩ := h (j,x) (i,false) v rfl
  simp only [materialize,eliminate,fits,Gate.execute,h₁,h₂,h₃,h₄,h₅,h₆,eq_self,and_self]

def layers : List (Fin m) → Table m → Table m × ℕ
  | [], t => (t,0)
  | i :: l, t =>
    let u := materialize t (eliminate i)
    let r := layers l u.1
    (r.1,u.2+r.2)

lemma layers_spec (xs : List (Fin m)) (t : Table m) :
    (Possible (layers xs t).1 ↔ Possible t) ∧
    ∀ j, j ∈ xs ∨ Ignores t j → Ignores (layers xs t).1 j := by
  induction xs generalizing t with
  | nil => exact ⟨Iff.rfl,fun _ h => h.resolve_left (List.not_mem_nil)⟩
  | cons i xs ih =>
    obtain ⟨hc,hi⟩ := ih (materialize t (eliminate i)).1
    refine ⟨hc.trans (eliminate_iff t i),?_⟩
    intro j h
    apply hi j
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (ignored_pivot _ _)
      · exact Or.inl h
    · exact Or.inr (still_ignored h _)

def finish (m : ℕ) : Gate m :=
  (pairGrid m).foldr (fun p g => .both (.read (p.1,false) (p.2,false)) g) (.bit true)

def solve (φ : List (Clause2 m)) : Bool × ℕ :=
  let u := initial φ
  let r := layers (List.finRange m) u.1
  let ans := (finish m).execute r.1
  (ans.1,u.2+r.2+ans.2)

lemma finish_spec (t : Table m) :
    ((finish m).execute t).1 = true ↔ Models t (fun _ => false) := by
  have aux : ∀ xs : List (Fin m × Fin m),
      ((xs.foldr (fun p g => Gate.both (.read (p.1,false) (p.2,false)) g) (.bit true)).execute t).1
        = true ↔ ∀ p ∈ xs, t ((p.1,false),(p.2,false)) = true := by
    intro xs
    induction xs with
    | nil => simp [Gate.execute]
    | cons p xs ih =>
      simp only [List.foldr_cons,Gate.execute,Bool.and_eq_true,ih,List.forall_mem_cons]
  rw [finish,aux]
  exact ⟨fun h i j => h (i,j) (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
    List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩),fun h p _ => h p.1 p.2⟩

theorem solve_correct (φ : List (Clause2 m)) : (solve φ).1 = true ↔ SAT φ := by
  let r := layers (List.finRange m) (initial φ).1
  obtain ⟨h,hi⟩ := layers_spec (List.finRange m) (initial φ).1
  change ((finish m).execute r.1).1 = true ↔ SAT φ
  rw [finish_spec,← compile_correct,← h]
  constructor
  · exact fun hm => ⟨_,hm⟩
  · rintro ⟨z,hz⟩ i j
    have hj : Ignores r.1 j := hi j (Or.inl (List.mem_finRange _))
    have hi' : Ignores r.1 i := hi i (Or.inl (List.mem_finRange _))
    rw [← (hj (j,z j) (i,false) false rfl).2,← (hi' (i,z i) (j,z j) false rfl).1]
    exact hz i j

theorem gate_count (φ : List (Clause2 m)) :
    (solve φ).2 =
      (m*2)*(m*2)*(6*φ.length+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1) := by
  have init : ∀ p : Address m, ((compile φ p).execute (fun _ => false)).2 = 6*φ.length+1 := by
    intro p
    induction φ with
    | nil => rfl
    | cons c φ ih =>
      change 5 + ((compile φ p).execute (fun _ => false)).2 + 1 = _
      rw [ih,List.length_cons,Nat.mul_succ]
      omega
  have step : ∀ (i : Fin m) (a : Address m) t, ((eliminate i a).execute t).2 = 19 :=
    fun _ _ _ => rfl
  have card : Fintype.card (Address m) = (m*2)*(m*2) := by simp [Address,Value]
  have start : (initial φ).2 = (m*2)*(m*2)*(6*φ.length+1) := by
    simp [initial,materialize,init,card]
  have it : ∀ xs : List (Fin m), ∀ t, (layers xs t).2 = xs.length*((m*2)*(m*2)*19) := by
    intro xs
    induction xs with
    | nil => intro t; simp [layers]
    | cons i xs ih =>
      intro t
      have cost : (materialize t (eliminate i)).2 = (m*2)*(m*2)*19 := by
        simp [materialize,step,card]
      rw [layers]
      dsimp only
      rw [cost,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have last : ∀ (t : Table m) (xs : List (Fin m × Fin m)),
      ((xs.foldr (fun p g => Gate.both (.read (p.1,false) (p.2,false)) g)
      (.bit true)).execute t).2 = 2*xs.length+1 := by
    intro t xs
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      simp only [List.foldr_cons,Gate.execute,List.length_cons]
      omega
  unfold solve
  dsimp only
  rw [start,it,List.length_finRange,finish,last,variables_length]

theorem budget_one {n : ℕ} (S : Fin m → Hereditary.Rows n) (g : Graph m) :
    Shared S g 1 ↔ Hereditary.Feasible Finset.univ S ∅ (cap n g 1) ∧
      (solve (formula S g)).1 = true := by
  rw [solve_correct,unit]

end PersistentPhylogeny.Elimination
