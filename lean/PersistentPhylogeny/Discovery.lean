module

public import PersistentPhylogeny.Adjacency

@[expose] public section

/-! Depth-first discovery with a stack of adjacency records. The
potential is the number of unconsumed adjacency entries, both queued
and at unvisited vertices. Both ends of a loop are charged. -/
namespace PersistentPhylogeny.Discovery

open SparseGraph

abbrev Stack := List (ℕ × Label)
abbrev Seen := Finset ℕ

def unmarked (B : Seen) (x : ℕ) : ℕ := if x ∈ B then 0 else 1

def reserve (B : Seen) : List Edge → ℕ
  | [] => 0
  | e :: es => unmarked B e.u+unmarked B e.v+reserve B es

lemma reserve_empty (es : List Edge) : reserve ∅ es = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [reserve,unmarked,Finset.notMem_empty,↓reduceIte,ih,List.length_cons]
    omega

lemma push_size (t : Lists) (x y z : ℕ) (a : Label) :
    (push t x y a z).length = (t z).length + if z = x then 1 else 0 := by
  unfold push
  split <;> simp

lemma change_mark (B : Seen) (x y : ℕ) (h : x ∉ B) :
    unmarked (insert x B) y + (if x = y then 1 else 0) = unmarked B y := by
  by_cases he : x = y
  · subst y
    simp [unmarked,h]
  · simp [unmarked,he,Ne.symm he]

lemma reserve_step (es : List Edge) (B : Seen) (x : ℕ) (h : x ∉ B) :
    reserve (insert x B) es + ((index es).1 x).length = reserve B es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hu := change_mark B x e.u h
    have hv := change_mark B x e.v h
    simp only [reserve,index,push_size]
    omega

def pushList (tail : Stack) : Stack → Stack × ℕ
  | [] => (tail,1)
  | p :: ps =>
    let t := pushList tail ps
    (p::t.1,t.2+5)

lemma pushList_eq (s tail : Stack) : pushList tail s = (s++tail,1+5*s.length) := by
  induction s with
  | nil => simp [pushList]
  | cons p ps ih => simp [pushList,ih,Nat.mul_succ,Nat.add_assoc]

structure Trace where
  seen : Seen
  labels : List Label
  work : ℕ

/-- One visited bit per vertex. The return stack builds the label list
in discovery order. The costs include the guard, reads, mark and cons. -/
def visit (t : Lists) : ℕ → Seen → Stack → Trace
  | 0, B, _ => ⟨B,[],2⟩
  | _+1, B, [] => ⟨B,[],2⟩
  | k+1, B, (x,a)::ps =>
    if x ∈ B then
      let r := visit t k B ps
      ⟨r.seen,r.labels,r.work+6⟩
    else
      let u := pushList ps (t x)
      let r := visit t k (insert x B) u.1
      ⟨r.seen,a::r.labels,r.work+u.2+12⟩

def unfinished (es : List Edge) (B : Seen) (ps : Stack) := reserve B es + ps.length

lemma visit_work (es : List Edge) (k : ℕ) (B : Seen) (ps : Stack)
    (hk : unfinished es B ps ≤ k) :
    let r := visit (index es).1 k B ps
    r.work ≤ 2+13*k+5*reserve B es ∧ r.labels.length ≤ k := by
  induction k generalizing B ps with
  | zero => simp [visit]
  | succ k ih =>
    cases ps with
    | nil => simp [visit]; omega
    | cons p ps =>
      obtain ⟨x,a⟩ := p
      simp only [unfinished,List.length_cons] at hk
      rw [visit]
      split
      next h =>
        obtain ⟨hw,hl⟩ := ih B ps (by unfold unfinished; omega)
        dsimp only
        constructor <;> omega
      next h =>
        have he := reserve_step es B x h
        have hm : unfinished es (insert x B) ((index es).1 x ++ ps) ≤ k := by
          rw [unfinished,List.length_append]
          omega
        obtain ⟨hw,hl⟩ := ih _ _ hm
        simp only [pushList_eq,List.length_cons]
        constructor <;> omega

/-- Each queued edge has a marked origin and every arc leaving the
marked set still occurs in the work stack. -/
structure Frontier (t : Lists) (s : ℕ) (B : Seen) (ps : Stack) : Prop where
  root : s ∈ B
  reach : ∀ y ∈ B, Path (Adjacent t) s y
  fromSeen : ∀ y a, (y,a) ∈ ps → ∃ x ∈ B, (y,a) ∈ t x
  pending : ∀ x ∈ B, ∀ y a, (y,a) ∈ t x → y ∈ B ∨ (y,a) ∈ ps

variable {t : Lists} {s x : ℕ} {a : Label} {B : Seen} {ps : Stack}

lemma skip (f : Frontier t s B ((x,a)::ps)) (h : x ∈ B) : Frontier t s B ps := by
  refine ⟨f.root,f.reach,fun y l hp => f.fromSeen y l (List.mem_cons_of_mem _ hp),?_⟩
  intro u hu y l hy
  rcases f.pending u hu y l hy with hb | hp
  · exact Or.inl hb
  rcases List.mem_cons.mp hp with he | hp
  · exact Or.inl ((Prod.mk.inj he).1.symm ▸ h)
  · exact Or.inr hp

lemma discover (f : Frontier t s B ((x,a)::ps)) :
    Frontier t s (insert x B) (t x ++ ps) := by
  obtain ⟨z,hz,he⟩ := f.fromSeen x a List.mem_cons_self
  refine ⟨Finset.mem_insert_of_mem f.root,?_,?_,?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact .trans (f.reach z hz) (.step ⟨a,he⟩)
    · exact f.reach y hy
  · intro y l hp
    rcases List.mem_append.mp hp with h | h
    · exact ⟨_,Finset.mem_insert_self _ _,h⟩
    obtain ⟨u,hu,he'⟩ := f.fromSeen y l (List.mem_cons_of_mem _ h)
    exact ⟨u,Finset.mem_insert_of_mem hu,he'⟩
  · intro u hu y l hy
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Or.inr (List.mem_append_left _ hy)
    rcases f.pending u hu y l hy with h | h
    · exact Or.inl (Finset.mem_insert_of_mem h)
    rcases List.mem_cons.mp h with he' | h
    · exact Or.inl (Finset.mem_insert.mpr (Or.inl (Prod.mk.inj he').1))
    · exact Or.inr (List.mem_append_right _ h)

def Grows (A : List Label) (P : ℕ → Prop) : List Label → Prop
  | [] => True
  | a :: ls => a ∈ A ∧ (∃ y, P y ∧ a.has y) ∧ Grows A (fun y => P y ∨ a.has y) ls

def Sound (A : List Label) (t : Lists) :=
  ∀ i j a, (j,a) ∈ t i → a ∈ A ∧ a.has i ∧ a.has j

lemma visit_correct (es : List Edge) (A : List Label) (s k : ℕ) (B : Seen) (ps : Stack)
    (h : Sound A (index es).1) (f : Frontier (index es).1 s B ps)
    (hk : unfinished es B ps ≤ k) (P : ℕ → Prop) (hp : ∀ x ∈ B, P x) :
    let r := visit (index es).1 k B ps
    Frontier (index es).1 s r.seen [] ∧ Grows A P r.labels ∧
      ∀ y ∈ r.seen, P y ∨ ∃ a ∈ r.labels, a.has y := by
  induction k generalizing B ps P with
  | zero =>
    cases ps with
    | nil => exact ⟨f,trivial,fun y hy => Or.inl (hp y hy)⟩
    | cons => simp only [unfinished,List.length_cons] at hk; omega
  | succ k ih =>
    cases ps with
    | nil => exact ⟨f,trivial,fun y hy => Or.inl (hp y hy)⟩
    | cons p ps =>
      obtain ⟨x,a⟩ := p
      simp only [unfinished,List.length_cons] at hk
      rw [visit]
      split
      next hx => exact ih _ _ (skip f hx) (by unfold unfinished; omega) P hp
      next hx =>
        have he := reserve_step es B x hx
        have hm : unfinished es (insert x B) ((index es).1 x ++ ps) ≤ k := by
          rw [unfinished,List.length_append]
          omega
        obtain ⟨z,hz,he'⟩ := f.fromSeen x a List.mem_cons_self
        obtain ⟨ha,hz',hx'⟩ := h _ _ _ he'
        have hP : ∀ y ∈ insert x B, P y ∨ a.has y := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Or.inr hx'
          · exact Or.inl (hp y hy)
        obtain ⟨hf,hg,hc⟩ := ih _ _ (discover f) hm (fun y => P y ∨ a.has y) hP
        rw [pushList_eq]
        refine ⟨hf,⟨ha,⟨z,hp z hz,hz'⟩,hg⟩,?_⟩
        intro y hy
        rcases hc y hy with (hy | hy) | ⟨l,hl,hh⟩
        · exact Or.inl hy
        · exact Or.inr ⟨_,List.mem_cons_self,hy⟩
        · exact Or.inr ⟨l,List.mem_cons_of_mem _ hl,hh⟩

end PersistentPhylogeny.Discovery
