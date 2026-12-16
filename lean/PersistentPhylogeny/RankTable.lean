module

public import PersistentPhylogeny.Adjacency

@[expose] public section

/-! Dense ranks run from zero to n-1. The table has one more address
for the right end of the last inclusive interval. Its entries count
marked rows strictly before an address. -/
namespace PersistentPhylogeny.RankTable

open SparseGraph

abbrev Marks := ℕ → Bool
abbrev Bank := ℕ → ℕ

def before (R : Marks) : ℕ → ℕ
  | 0 => 0
  | j+1 => before R j + if R j then 1 else 0

def make (R : Marks) : ℕ → Bank × ℕ
  | 0 => (fun _ => 0,2)
  | j+1 =>
    let p := make R j
    let v := p.1 j + if R j then 1 else 0
    (fun i => if i = j+1 then v else p.1 i,p.2+9)

lemma make_spec (R : Marks) (n : ℕ) :
    (make R n).2 = 2+9*n ∧ ∀ i ≤ n, (make R n).1 i = before R i := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    rfl
  | succ n ih =>
    constructor
    · change (make R n).2 + 9 = _
      rw [ih.1]
      omega
    · intro i hi
      rw [make]
      dsimp only
      split
      next h => rw [h,ih.2 n le_rfl,before]
      next h => exact ih.2 i (by omega)

variable {R : Marks} {x i j n : ℕ}

lemma mono (R : Marks) : Monotone (before R) := by
  intro i j h
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]
    · exact (ih (by omega)).trans (show before R j ≤ before R (j+1) by
        rw [before]
        exact Nat.le_add_right _ _)

lemma cap (R : Marks) (n : ℕ) : before R n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [before]; split <;> omega

lemma jumps (hx : R x = true) : before R (x+1) = before R x + 1 := by
  simp only [before, hx, ↓reduceIte]

lemma rank_lt (hx : R x = true) : before R x < before R j ↔ x < j := by
  constructor
  · exact fun h => Nat.lt_of_not_ge (fun g => Nat.not_le_of_gt h (mono R g))
  · intro h
    have a := mono R (show x+1 ≤ j from h)
    rw [jumps hx] at a
    exact a

lemma locate (h : i < before R n) : ∃ x < n, R x = true ∧ before R x = i := by
  induction n with
  | zero => simp [before] at h
  | succ n ih =>
    by_cases e : i < before R n
    · obtain ⟨x,hx,hm,he⟩ := ih e
      exact ⟨x,by omega,hm,he⟩
    · rw [before] at h
      split at h
      next a => exact ⟨n,by omega,a,by omega⟩
      next => omega

lemma positive : before R i < before R j ↔ ∃ x, i ≤ x ∧ x < j ∧ R x = true := by
  constructor
  · intro h
    obtain ⟨x,hx,hm,he⟩ := locate h
    refine ⟨x,?_,hx,hm⟩
    by_contra hg
    have hlt := (rank_lt hm).mpr (lt_of_not_ge hg)
    omega
  · rintro ⟨x,ha,hb,hm⟩
    exact (mono R ha).trans_lt ((rank_lt hm).mpr hb)

def slice (p : Bank) (s : Span) : Option Span :=
  let l := p s.lo
  let u := p (s.hi+1)
  if e : l < u then some ⟨l,u-1,by omega⟩ else none

def onSpan (s : Option Span) (i : ℕ) : Prop :=
  ∃ t, s = some t ∧ t.has i

lemma on_some (s : Span) (i : ℕ) : onSpan (some s) i ↔ s.has i := by
  constructor
  · rintro ⟨t,e,h⟩
    exact (Option.some.inj e).symm ▸ h
  · exact fun h => ⟨s,rfl,h⟩

lemma slice_spec (R : Marks) (n : ℕ) (s : Span) (h : s.hi < n) :
    (∀ t, slice (make R n).1 s = some t → t.hi < before R n) ∧
    ∀ x, R x = true → (onSpan (slice (make R n).1 s) (before R x) ↔ s.has x) := by
  have h₁ := (make_spec R n).2 s.lo (s.ordered.trans h.le)
  have h₂ := (make_spec R n).2 (s.hi+1) h
  have h₃ := mono R (show s.hi+1 ≤ n from h)
  unfold slice
  dsimp only
  split
  next e =>
    constructor
    · rintro t a
      obtain rfl := Option.some.inj a
      change (make R n).1 (s.hi+1) - 1 < _
      rw [h₂]
      omega
    · intro x hx
      have l := rank_lt (j := s.lo) hx
      have u := rank_lt (j := s.hi+1) hx
      simp only [on_some, Span.has, h₁, h₂]
      omega
  next e =>
    rw [h₁, h₂] at e
    refine ⟨by simp,?_⟩
    intro x hx
    have hn : ¬ s.has x := fun h' => e (positive.mpr ⟨x,h'.1,Nat.lt_succ_of_le h'.2,hx⟩)
    simp [onSpan,hn]

def merge (id : ℕ) : Option Span → Option Span → Option Label
  | none, none => none
  | some s, none => some ⟨id,s,s⟩
  | none, some t => some ⟨id,t,t⟩
  | some s, some t => some ⟨id,s,t⟩

def mapped (p : Bank) (a : Label) :=
  merge a.id (slice p a.left) (slice p a.right)

lemma merge_has (id : ℕ) (s t : Option Span) (j : ℕ) :
    (∃ z, merge id s t = some z ∧ z.has j) ↔ onSpan s j ∨ onSpan t j := by
  cases s <;> cases t <;> simp [merge,onSpan,Label.has]

lemma merge_bounds (id : ℕ) (s t : Option Span) (d : ℕ)
    (hs : ∀ a, s = some a → a.hi < d) (ht : ∀ b, t = some b → b.hi < d)
    (z : Label) (hz : merge id s t = some z) :
    z.id = id ∧ z.left.hi < d ∧ z.right.hi < d := by
  cases s with
  | none =>
    cases t with
    | none => simp [merge] at hz
    | some b =>
      rw [merge] at hz
      obtain rfl := Option.some.inj hz
      exact ⟨rfl,ht _ rfl,ht _ rfl⟩
  | some a =>
    cases t with
    | none =>
      rw [merge] at hz
      obtain rfl := Option.some.inj hz
      exact ⟨rfl,hs _ rfl,hs _ rfl⟩
    | some b =>
      rw [merge] at hz
      obtain rfl := Option.some.inj hz
      exact ⟨rfl,hs _ rfl,ht _ rfl⟩

lemma mapped_spec (R : Marks) (n : ℕ) (a : Label) (ha : a.left.hi < n ∧ a.right.hi < n) :
    (∀ z, mapped (make R n).1 a = some z →
      z.id = a.id ∧ z.left.hi < before R n ∧ z.right.hi < before R n) ∧
    ∀ x, R x = true →
      ((∃ z, mapped (make R n).1 a = some z ∧ z.has (before R x)) ↔ a.has x) := by
  obtain ⟨hs,hx⟩ := slice_spec R n a.left ha.1
  obtain ⟨ht,hy⟩ := slice_spec R n a.right ha.2
  refine ⟨merge_bounds _ _ _ _ hs ht,?_⟩
  intro x h
  rw [mapped,merge_has,hx x h,hy x h]
  rfl

/-- Each input label needs four indexed prefix reads, two endpoint
increments, two length tests, up to two subtractions and a bounded
number of pointer, record and control instructions. -/
def convert (p : Bank) : List Label → List Label × ℕ
  | [] => ([],2)
  | a :: xs =>
    let b := convert p xs
    let x := mapped p a
    match x with
    | none => (b.1,b.2+18)
    | some z => (z::b.1,b.2+26)

lemma converted (p : Bank) (A : List Label) :
    (convert p A).2 ≤ 2+26*A.length ∧ (convert p A).1.length ≤ A.length ∧
    ∀ z, z ∈ (convert p A).1 ↔ ∃ a ∈ A, mapped p a = some z := by
  induction A with
  | nil => simp [convert]
  | cons a xs ih =>
    obtain ⟨hw,hl,he⟩ := ih
    rw [convert,List.length_cons]
    cases e : mapped p a with
    | none =>
      refine ⟨show (convert p xs).2+18 ≤ _ by omega,hl.trans (Nat.le_succ _),?_⟩
      intro z
      simpa only [List.mem_cons,exists_eq_or_imp,e,reduceCtorEq,false_or] using he z
    | some b =>
      refine ⟨show (convert p xs).2+26 ≤ _ by omega,Nat.succ_le_succ hl,?_⟩
      intro z
      change z ∈ b::(convert p xs).1 ↔ _
      simp only [List.mem_cons,exists_eq_or_imp,e,Option.some.injEq,he]
      exact or_congr eq_comm Iff.rfl

def project (R : Marks) (n : ℕ) (A : List Label) :=
  let p := make R n
  let b := convert p.1 A
  (b.1,p.2+b.2+2)

theorem rank_projection (R : Marks) (n : ℕ) (A : List Label) (ha : Bounded n A) :
    let b := project R n A
    b.2 ≤ 6+9*n+26*A.length ∧ b.1.length ≤ A.length ∧ Bounded (before R n) b.1 ∧
    (∀ j < before R n, ∃ x < n, R x = true ∧ before R x = j) ∧
    (∀ z, z ∈ b.1 ↔ ∃ a ∈ A, mapped (make R n).1 a = some z) ∧
    ∀ a ∈ A, ∀ x, R x = true →
      ((∃ z ∈ b.1, mapped (make R n).1 a = some z ∧ z.id = a.id ∧ z.has (before R x)) ↔
        a.has x) := by
  obtain ⟨hw,hl,he⟩ := converted (make R n).1 A
  refine ⟨?_,hl,?_,fun _ h => locate h,he,?_⟩
  · change (make R n).2 + (convert (make R n).1 A).2 + 2 ≤ _
    rw [(make_spec R n).1]
    omega
  · intro z hz
    obtain ⟨a,h,e⟩ := (he z).mp hz
    exact ((mapped_spec R n a (ha _ h)).1 z e).2
  · intro a h x hx
    obtain ⟨hm,hh⟩ := mapped_spec R n a (ha _ h)
    constructor
    · rintro ⟨z,_,e,_,hu⟩
      exact (hh x hx).mp ⟨z,e,hu⟩
    · intro hy
      obtain ⟨z,e,hu⟩ := (hh x hx).mpr hy
      exact ⟨z,(he z).mpr ⟨a,h,e⟩,e,(hm z e).1,hu⟩

end PersistentPhylogeny.RankTable
