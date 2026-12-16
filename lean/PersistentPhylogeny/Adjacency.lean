module

public import PersistentPhylogeny.SparseGraph

@[expose] public section

namespace PersistentPhylogeny.SparseGraph

abbrev Lists := ℕ → List (ℕ × Label)

def push (t : Lists) (x y : ℕ) (a : Label) : Lists :=
  fun i => if i = x then (y,a) :: t i else t i

def index : List Edge → Lists × ℕ
  | [] => (fun _ => [],1)
  | e :: es =>
    let t := index es
    let u := push t.1 e.u e.v e.label
    (push u e.v e.u e.label,t.2+14)

lemma index_cost (es : List Edge) : (index es).2 = 1 + es.length*14 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [index,ih,Nat.succ_mul,Nat.add_assoc]

lemma mem_push (t : Lists) (x y : ℕ) (a : Label) (i j : ℕ) (l : Label) :
    (j,l) ∈ push t x y a i ↔ (i = x ∧ j = y ∧ l = a) ∨ (j,l) ∈ t i := by
  by_cases h : i = x <;> simp [push,h]

lemma index_spec (es : List Edge) (i j : ℕ) (l : Label) :
    (j,l) ∈ (index es).1 i ↔ (⟨i,j,l⟩ : Edge) ∈ es ∨ (⟨j,i,l⟩ : Edge) ∈ es := by
  induction es with
  | nil => simp [index]
  | cons e es ih =>
    rcases e with ⟨x,y,a⟩
    simp only [index,mem_push,ih,List.mem_cons,Edge.mk.injEq]
    tauto

inductive Path (E : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | refl (x : ℕ) : Path E x x
  | step {x y : ℕ} (h : E x y) : Path E x y
  | symm {x y : ℕ} : Path E x y → Path E y x
  | trans {x y z : ℕ} : Path E x y → Path E y z → Path E x z

lemma map_path {E D : ℕ → ℕ → Prop} (f : ∀ x y, E x y → Path D x y)
    {x y : ℕ} (h : Path E x y) : Path D x y := by
  induction h with
  | refl x => exact .refl _
  | step h => exact f _ _ h
  | symm _ ih => exact .symm ih
  | trans _ _ ih ij => exact .trans ih ij

def Adjacent (t : Lists) (x y : ℕ) := ∃ a, (y,a) ∈ t x
def SameLabel (A : List Label) (x y : ℕ) := ∃ a ∈ A, a.has x ∧ a.has y

def Bounded (d : ℕ) (A : List Label) : Prop :=
  ∀ a ∈ A, a.left.hi < d ∧ a.right.hi < d

lemma line_path {A : List Label} {d : ℕ} {es : List Edge}
    (hc : Covers (runs A) 0 d es) {s : Run} (hs : s ∈ runs A) (hd : s.span.hi < d)
    {y : ℕ} (hy : s.span.has y) :
    Path (Joins es) s.span.lo y := by
  obtain ⟨hl,hu⟩ := hy
  induction y with
  | zero =>
    have h : s.span.lo = 0 := by omega
    rw [h]
    exact .refl _
  | succ y ih =>
    by_cases he : s.span.lo = y+1
    · rw [he]
      exact .refl _
    exact .trans (ih (by omega) (by omega))
      (.step (hc s hs y (by omega) (by omega) (by omega) (by omega)))

lemma label_path {A : List Label} {d : ℕ} (hd : Bounded d A)
    {a : Label} (ha : a ∈ A) {x : ℕ} (hx : a.has x) :
    Path (Joins (sparse d A).1) a.left.lo x := by
  obtain ⟨_,_,_,hc,hb⟩ := sparse_shape d A
  rcases hx with h | h
  · exact line_path hc (s := ⟨a.left,a⟩) ((runs_spec _ _).mpr ⟨ha,Or.inl rfl⟩)
      (hd _ ha).1 h
  · exact .trans (.step (hb a ha))
      (line_path hc (s := ⟨a.right,a⟩) ((runs_spec _ _).mpr ⟨ha,Or.inr rfl⟩)
        (hd _ ha).2 h)

def buildGraph (d : ℕ) (A : List Label) : Lists × ℕ :=
  let es := sparse d A
  let t := index es.1
  (t.1,es.2+t.2)

theorem sparse_components (d : ℕ) (A : List Label) (hd : Bounded d A) :
    (sparse d A).1.length ≤ d+A.length ∧
    (buildGraph d A).2 ≤ 4 + 28*d + 41*A.length ∧
    (∀ i j a, (j,a) ∈ (buildGraph d A).1 i → a ∈ A ∧ a.has i ∧ a.has j) ∧
    ∀ x y, Path (Adjacent (buildGraph d A).1) x y ↔ Path (SameLabel A) x y := by
  obtain ⟨hl,hc,hs,_,_⟩ := sparse_shape d A
  have sound : ∀ i j a, (j,a) ∈ (buildGraph d A).1 i → a ∈ A ∧ a.has i ∧ a.has j := by
    intro i j a h
    rcases (index_spec (sparse d A).1 i j a).mp h with h | h
    · exact hs _ h
    · have z := hs _ h
      exact ⟨z.1,z.2.2,z.2.1⟩
  refine ⟨hl,?_,sound,?_⟩
  · change (sparse d A).2 + (index (sparse d A).1).2 ≤ _
    rw [index_cost,hc]
    omega
  · intro x y
    constructor
    · apply map_path
      rintro i j ⟨a,ha⟩
      exact .step ⟨a,sound i j a ha⟩
    · have sub : ∀ i j, Joins (sparse d A).1 i j → Path (Adjacent (buildGraph d A).1) i j := by
        rintro i j ⟨a,ha⟩
        exact .step ⟨a,(index_spec _ _ _ _).mpr (Or.inl ha)⟩
      apply map_path
      rintro i j ⟨a,ha,hi,hj⟩
      exact map_path sub (.trans (.symm (label_path hd ha hi)) (label_path hd ha hj))

end PersistentPhylogeny.SparseGraph
