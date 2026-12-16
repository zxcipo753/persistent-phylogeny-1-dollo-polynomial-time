module

public import PersistentPhylogeny.FlatRetries

@[expose] public section

/-! Big-step failure semantics on full row masks. Row i is bit i.
A mask is the set of its true addresses, extended by zero indefinitely.
No column is a placeholder for an attached instance. The only quotient
is taken inside the safety test. A chart checks every original row, the
order and coverage of its signatures, and strict domination of every
omitted black column. Small components can use the literal bit evaluator. -/
namespace PersistentPhylogeny.Expanded

open Search
open scoped Classical

abbrev Mask := Set ℕ
abbrev Columns := List Mask
abbrev Digits := List ℕ

def below (n : ℕ) : Mask := {i | i < n}
def pair (i j : ℕ) : Mask := {x | x = i ∨ x = j}
def singleBit (i : ℕ) : Mask := {x | x = i}
def X (t : ℕ) := below (t+2)
def Y (t : ℕ) := pair (t+1) (t+2)
def Z (t : ℕ) := pair (t+2) (t+3)
def star (t : ℕ) : Mask := {i | 3 ≤ i ∧ i ≤ t}

structure Full where
  width : ℕ
  black : Columns
  red : Columns

def Full.all (g : Full) := g.black ++ g.red

def Proper (n : ℕ) (A : Mask) :=
  (∀ i ∈ A, i < n) ∧ (∃ i, i < n ∧ i ∉ A) ∧ A.Nonempty

/-- A colouring constant on each edge is constant throughout the block.
Together with properness this certifies one component in normal form. -/
def Block (g : Full) :=
  (∀ A ∈ g.all, Proper g.width A) ∧
  (∀ p : ℕ → Prop, (∀ A ∈ g.all, ∀ i ∈ A, ∀ j ∈ A, p i → p j) →
    p 0 → ∀ i, i < g.width → p i) ∧ 1 < g.width

def Separate (A B : Mask) := ∀ i ∈ A, i ∉ B

def Compatible (r : Columns) :=
  ∀ A ∈ r, ∀ B ∈ r, A ⊆ B ∨ B ⊆ A ∨ Separate A B

def Within (U : Mask) (b : Columns) := ∀ A ∈ b, A ⊆ U
def Free (U : Mask) (b : Columns) := ∀ A ∈ b, A ⊆ U ∨ Separate A U

/-- Delete a universal edge of either colour, preserving column order.
Edges disjoint from the deleted component need not be universal. -/
inductive Sweep : Columns → Columns → Columns → Columns → Prop
  | done (b r) : Sweep b r b r
  | black {p q r b' r' : Columns} (A : Mask) (f : Free A ((p++q)++r))
      (s : Sweep (p++q) r b' r') : Sweep (p++A::q) r b' r'
  | red {b p q b' r' : Columns} (A : Mask) (f : Free A (b++(p++q)))
      (s : Sweep b (p++q) b' r') : Sweep b (p++A::q) b' r'

/-- The first component occupies the low bits. Any other components,
before or after their own cleanup, have strictly greater row masks. -/
def First (b r : Columns) (h : Full) :=
  Block h ∧ ∃ u v, b = h.black++u ∧ r = v++h.red ∧
    ∀ A ∈ u++v, ∀ i ∈ A, h.width ≤ i

def Gain (g : Full) (S : Mask) (h : Full) :=
  ∃ p q b r, g.black = p++S::q ∧
    Sweep (p++q) ((below g.width \ S)::g.red) b r ∧ First b r h

def enc (q : Digits) := (q.map (fun i => 2^i)).sum

def orderedDigits (d : ℕ) (l : List Digits) : Prop :=
  ∀ q ∈ l, q.Pairwise (· < ·) ∧ ∀ i ∈ q, i < d

instance orderedDec (d : ℕ) (l : List Digits) : Decidable (orderedDigits d l) := by
  unfold orderedDigits
  infer_instance

def pull (w : ℕ) (f : ℕ → ℕ) (q : Digits) : Mask := {i | i < w ∧ f i ∈ q}

def ColumnsOf (w : ℕ) (f : ℕ → ℕ) (b : List Digits) := b.map (pull w f)

def chart (w d : ℕ) (f : ℕ → ℕ) :=
  (∀ i, i < w → f i < d) ∧ (∀ i j, i ≤ j → j < w → f i ≤ f j) ∧
  ∀ i, i < d → ∃ x, x < w ∧ f x = i

def Dominated (b keep : Columns) := ∀ A ∈ b, ∃ B ∈ keep, A ⊆ B ∧ ∃ i ∈ B, i ∉ A

/-- Source order is the order of the first row of each signature.
The suffix still goes through the maximal-column filter. Duplicate
rows are represented by one nonempty fibre in the projected test. -/
def Choices (active : Bool) (g : Full) (xs : Columns) :=
  Compatible g.red ∧ ∃ (d : ℕ) (f : ℕ → ℕ) (old : Columns) (b r qs : List Digits),
    chart g.width d f ∧ orderedDigits d (b++r++qs) ∧
    g.black = old ++ ColumnsOf g.width f b ∧ Dominated old (ColumnsOf g.width f b) ∧
    (if active then g.red else []) = ColumnsOf g.width f r ∧
    candidates (plain (b.map enc) (r.map enc)) active = qs.map (fun q => [enc q]) ∧
    xs = ColumnsOf g.width f qs

structure Branch where
  source : Mask
  child : Full
  cost : ℕ

/-- Failure derivations contain every retry and the first failing
component of each. The red-crossing cut is made at entry. The terminal
rule runs the original uncompressed bit search with enough depth to
exhaust every remaining black column. -/
inductive Fails (a : Bool) : Full → ℕ → Prop
  | literal {g : Full} {n : ℕ} (b r : List Digits)
      (valid : orderedDigits g.width (b++r))
      (hb : g.black = ColumnsOf g.width id b)
      (hr : g.red = ColumnsOf g.width id r)
      (result : flat a (b.length+1) [plain (b.map enc) (r.map enc)] = (false,n)) :
      Fails a g n
  | crossing {g : Full} (h : ¬ Compatible g.red) : Fails a g 1
  | node {g : Full} (xs : List Branch)
      (connected : Block g) (list : Choices a g (xs.map Branch.source))
      (gains : ∀ x ∈ xs, Gain g x.source x.child)
      (calls : ∀ x ∈ xs, Fails a x.child x.cost) :
      Fails a g ((xs.map Branch.cost).sum+1)

/-- One permitted first trial, with full rollback on failure. -/
def FailedTrial (a : Bool) (g : Full) (S : Mask) (n : ℕ) :=
  Block g ∧ ∃ xs h, Choices a g xs ∧ S ∈ xs ∧ Gain g S h ∧ Fails a h n

def width (k : ℕ) := 4+4*k
def base (red : Bool) : Columns :=
  if red then [pair 0 1,pair 0 3,pair 2 3] else [pair 0 1,pair 0 2,pair 1 3,pair 2 3]

def bank (red : Bool) : ℕ → Columns
  | 0 => base red
  | k+1 => bank red k ++ [X (width k),Y (width k),Z (width k)]

def reds (red : Bool) : Columns := if red then [below 3] else []

def layers (red : Bool) (k : ℕ) : Full := ⟨width k,bank red k,reds red⟩
def F (k : ℕ) := layers false k
def J (k : ℕ) := layers true k
def K (k : ℕ) : Full :=
  ⟨width k+1,bank true k ++ [star (width k),below (width k)],[]⟩

def middleOf (g : Full) : Full :=
  ⟨g.width+3,g.black++[X g.width,Y g.width],X g.width::g.red⟩

def side (g : Full) : Full :=
  ⟨g.width+3,g.black++[Y g.width],singleBit (g.width+2)::X g.width::g.red⟩

def above (g : Full) : Full :=
  ⟨g.width+4,g.black++[X g.width,Y g.width,Z g.width],g.red⟩

lemma layer_succ (r : Bool) (k : ℕ) : layers r (k+1) = above (layers r k) := by
  have e : width (k+1) = width k+4 := by unfold width; omega
  simp only [layers,above,bank,e]

end PersistentPhylogeny.Expanded
