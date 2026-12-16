module

public import PersistentPhylogeny.ChildRanks

@[expose] public section

/-! Two prefix arrays count rows inside and outside a proposed clade.
There is no disjointness or ordering requirement on the two runs.
In particular a repeated run still yields the correct crossing bit. -/
namespace PersistentPhylogeny.IntervalCrossing

open RankTable ChildRanks SparseGraph Hereditary

abbrev Bit := Bool × ℕ

def probe (p : Bank) (i j : ℕ) : Bit := (decide (p i < p j),3)
def either (u v : Bit) : Bit := (u.1 || v.1,u.2+v.2+1)
def both (u v : Bit) : Bit := (u.1 && v.1,u.2+v.2+1)
def spanHit (p : Bank) (s : Span) : Bit :=
  let r := probe p s.lo (s.hi+1)
  (r.1,r.2+3)

def inside (p : Bank) (a : Label) :=
  either (spanHit p a.left) (spanHit p a.right)

def outside (p : Bank) (n : ℕ) (a : Label) : Bit :=
  let s := a.left
  let t := a.right
  let x := either (probe p 0 (min s.lo t.lo)) (probe p (max s.hi t.hi+1) n)
  let y := either (probe p (s.hi+1) t.lo) (probe p (t.hi+1) s.lo)
  let z := either x y
  (z.1,z.2+12)

def test (p q : Bank) (n : ℕ) (a : Label) : Bit :=
  both (inside p a) (both (outside p n a) (inside q a))

def invert (R : Marks) : Marks := fun i => !(R i)

def clade (n : ℕ) (R : Marks) : Rows n := Finset.univ.filter fun x => R x.val = true

lemma clade_mem {n : ℕ} (x : Fin n) (R : Marks) : x ∈ clade n R ↔ R x.val = true := by
  simp [clade]

lemma probe_eq (R : Marks) (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    (probe (make R n).1 i j).1 = true ↔ ∃ x, i ≤ x ∧ x < j ∧ R x = true := by
  change decide ((make R n).1 i < (make R n).1 j) = true ↔ _
  rw [decide_eq_true_eq,(make_spec R n).2 i hi,(make_spec R n).2 j hj,positive]

lemma span_eq (R : Marks) (n : ℕ) (s : Span) (h : s.hi < n) :
    (spanHit (make R n).1 s).1 = true ↔ ∃ x : Fin n, R x.val = true ∧ s.has x.val := by
  refine (probe_eq R n s.lo (s.hi+1) (s.ordered.trans h.le) h).trans ?_
  constructor
  · rintro ⟨x,h₁,h₂,hx⟩
    exact ⟨⟨x,by omega⟩,hx,h₁,by change x ≤ s.hi; omega⟩
  · rintro ⟨x,hx,h₁,h₂⟩
    exact ⟨x.val,h₁,Nat.lt_succ_of_le h₂,hx⟩

lemma inside_eq (R : Marks) (n : ℕ) (a : Label) (ha : a.left.hi < n ∧ a.right.hi < n) :
    (inside (make R n).1 a).1 = true ↔ ∃ x : Fin n, R x.val = true ∧ a.has x.val := by
  simp only [inside,either,Bool.or_eq_true,span_eq R n _ ha.1,span_eq R n _ ha.2,
    Label.has]
  constructor
  · rintro (⟨x,hx,hl⟩ | ⟨x,hx,hr⟩)
    · exact ⟨x,hx,Or.inl hl⟩
    · exact ⟨x,hx,Or.inr hr⟩
  · rintro ⟨x,hx,hl | hr⟩
    · exact Or.inl ⟨x,hx,hl⟩
    · exact Or.inr ⟨x,hx,hr⟩

lemma outside_eq (R : Marks) (n : ℕ) (a : Label) (ha : a.left.hi < n ∧ a.right.hi < n) :
    (outside (make R n).1 n a).1 = true ↔ ∃ x : Fin n, R x.val = true ∧ ¬ a.has x.val := by
  have l := a.left.ordered
  have r := a.right.ordered
  have e₁ := probe_eq R n 0 (min a.left.lo a.right.lo) (Nat.zero_le _) (by omega)
  have e₂ := probe_eq R n (max a.left.hi a.right.hi+1) n (by omega) le_rfl
  have e₃ := probe_eq R n (a.left.hi+1) a.right.lo ha.1 (by omega)
  have e₄ := probe_eq R n (a.right.hi+1) a.left.lo ha.2 (by omega)
  simp only [outside,either,Bool.or_eq_true,e₁,e₂,e₃,e₄,Label.has,Span.has]
  constructor
  · rintro ((⟨x,h₁,h₂,hx⟩ | ⟨x,h₁,h₂,hx⟩) | (⟨x,h₁,h₂,hx⟩ | ⟨x,h₁,h₂,hx⟩)) <;>
      refine ⟨⟨x,by omega⟩,hx,?_⟩ <;> dsimp only <;> omega
  · rintro ⟨x,hx,hn⟩
    by_cases e : x.val < min a.left.lo a.right.lo
    · exact Or.inl (Or.inl ⟨x.val,Nat.zero_le _,e,hx⟩)
    by_cases f : max a.left.hi a.right.hi < x.val
    · exact Or.inl (Or.inr ⟨x.val,f,x.isLt,hx⟩)
    by_cases g : x.val < a.right.lo
    · exact Or.inr (Or.inl ⟨x.val,by omega,g,hx⟩)
    · exact Or.inr (Or.inr ⟨x.val,by omega,by omega,hx⟩)

lemma test_spec (R : Marks) (n : ℕ) (a : Label) (ha : a.left.hi < n ∧ a.right.hi < n) :
    (test (make R n).1 (make (invert R) n).1 n a).1 = true ↔
      Crosses (clade n R) (supportOf n a) := by
  have h : ∀ i, invert R i = true ↔ ¬ R i = true := by
    intro i
    unfold invert
    cases R i <;> decide
  simp only [test,both,Bool.and_eq_true,inside_eq R n a ha,inside_eq (invert R) n a ha,
    outside_eq R n a ha,h,Crosses,Finset.Nonempty,Finset.mem_inter,Finset.mem_sdiff,
    clade_mem,member]
  exact and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => and_comm))

/-- The output keeps the original column identifiers in input order. -/
def classify (p q : Bank) (n : ℕ) : List Label → List ℕ × ℕ
  | [] => ([],2)
  | a :: xs =>
    let v := test p q n a
    let t := classify p q n xs
    (if v.1 then a.id::t.1 else t.1,t.2+v.2+8)

lemma classified (R : Marks) (n : ℕ) (A : List Label) (ha : Bounded n A) :
    let b := classify (make R n).1 (make (invert R) n).1 n A
    b.2 = 2+63*A.length ∧
    b.1 = (A.filter fun a => decide (Crosses (clade n R) (supportOf n a))).map Label.id := by
  induction A with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨hw,he⟩ := ih (fun z h => ha _ (List.mem_cons_of_mem a h))
    let p := (make R n).1
    let q := (make (invert R) n).1
    have hv : (test p q n a).2 = 55 := rfl
    have ht := test_spec R n a (ha _ List.mem_cons_self)
    constructor
    · change (classify p q n xs).2+(test p q n a).2+8 = _
      change (classify p q n xs).2 = _ at hw
      rw [hv,hw,List.length_cons]
      omega
    · simp only [classify,he,List.filter_cons,decide_eq_true_eq,ht]
      split <;> rfl

def crossings (R : Marks) (n : ℕ) (A : List Label) :=
  let p := make R n
  let q := make (invert R) n
  let b := classify p.1 q.1 n A
  (b.1,p.2+q.2+n+b.2+4)

theorem interval_crossings (R : Marks) (n : ℕ) (A : List Label) (ha : Bounded n A) :
    let b := crossings R n A
    b.2 = 10+19*n+63*A.length ∧
    b.1 = (A.filter fun a => decide (Crosses (clade n R) (supportOf n a))).map Label.id := by
  obtain ⟨hw,he⟩ := classified R n A ha
  refine ⟨?_,he⟩
  unfold crossings
  dsimp only
  rw [(make_spec R n).1,(make_spec (invert R) n).1,hw]
  omega

end PersistentPhylogeny.IntervalCrossing
