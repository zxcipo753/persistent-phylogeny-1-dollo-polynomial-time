module

public import PersistentPhylogeny.Intervals

@[expose] public section

/-! Inclusive nonempty runs on a line. A one-run label can repeat its
run. The only bridge then is a harmless loop. Edge witnesses are pointers
to input labels. Each bucket stores the run reaching farthest to the right. -/
namespace PersistentPhylogeny.SparseGraph

structure Span where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi

structure Label where
  id : ℕ
  left : Span
  right : Span

structure Run where
  span : Span
  label : Label

structure Edge where
  u : ℕ
  v : ℕ
  label : Label

def Span.has (s : Span) (x : ℕ) := s.lo ≤ x ∧ x ≤ s.hi
def Label.has (a : Label) (x : ℕ) := a.left.has x ∨ a.right.has x

def runs : List Label → List Run
  | [] => []
  | a :: rest => ⟨a.left,a⟩ :: ⟨a.right,a⟩ :: runs rest

lemma runs_spec (A : List Label) (s : Run) :
    s ∈ runs A ↔ s.label ∈ A ∧ (s.span = s.label.left ∨ s.span = s.label.right) := by
  induction A with
  | nil => simp [runs]
  | cons a rest ih =>
    rcases s with ⟨t,b⟩
    by_cases he : b = a
    · subst b
      simp [runs, ih]; tauto
    · simp [runs,ih,he]

lemma runs_length (A : List Label) : (runs A).length = 2*A.length := by
  induction A with
  | nil => rfl
  | cons a rest ih => simp [runs,ih,Nat.mul_succ]

def better : Option Run → Option Run → Option Run
  | none, b => b
  | some a, none => some a
  | some a, some b => if a.span.hi < b.span.hi then some b else some a

def Best (P : Run → Prop) : Option Run → Prop
  | none => ∀ a, ¬ P a
  | some s => P s ∧ ∀ a, P a → a.span.hi ≤ s.span.hi

lemma combine {P Q T : Run → Prop} {a b : Option Run} (h : Best P a) (g : Best Q b)
    (eq : ∀ s, T s ↔ P s ∨ Q s) : Best T (better a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact fun s hs => ((eq s).mp hs).elim (h s) (g s)
    | some b => exact ⟨(eq b).mpr (Or.inr g.1),fun s hs => g.2 s (((eq s).mp hs).resolve_left (h s))⟩
  | some a =>
    cases b with
    | none => exact ⟨(eq a).mpr (Or.inl h.1),fun s hs => h.2 s (((eq s).mp hs).resolve_right (g s))⟩
    | some b =>
      rw [better]
      split
      next hab =>
        exact ⟨(eq b).mpr (Or.inr g.1),fun s hs => ((eq s).mp hs).elim
          (fun hp => (h.2 s hp).trans hab.le) (g.2 s)⟩
      next hab =>
        exact ⟨(eq a).mpr (Or.inl h.1),fun s hs => ((eq s).mp hs).elim
          (h.2 s) (fun hq => (g.2 s hq).trans (Nat.le_of_not_gt hab))⟩

abbrev Buckets := ℕ → Option Run

/-- Unwritten cells are empty. An update replaces one pointer at the
left endpoint. The address domain used for valid input is [0,d). -/
def bucket : List Run → Buckets × ℕ
  | [] => (fun _ => none,1)
  | a :: rest =>
    let r := bucket rest
    let b := better (some a) (r.1 a.span.lo)
    ((fun i => if i = a.span.lo then b else r.1 i),r.2+10)

lemma bucket_spec (ss : List Run) (x : ℕ) :
    Best (fun s => s ∈ ss ∧ s.span.lo = x) ((bucket ss).1 x) ∧
    (bucket ss).2 = 1+ss.length*10 := by
  induction ss with
  | nil => exact ⟨fun s h => List.not_mem_nil h.1,rfl⟩
  | cons a rest ih =>
    constructor
    · rw [bucket]
      dsimp only
      split
      next hx =>
        have ha : Best (fun s => s = a) (some a) := ⟨rfl,fun _ h => h ▸ le_rfl⟩
        rw [← hx]
        apply combine ha ih.1
        intro s
        simp only [List.mem_cons]
        constructor
        · rintro ⟨hs|hs,he⟩
          · exact Or.inl hs
          · exact Or.inr ⟨hs,he⟩
        · rintro (rfl|⟨hs,he⟩)
          · exact ⟨Or.inl rfl,hx.symm⟩
          · exact ⟨Or.inr hs,he⟩
      next hx =>
        have eq : (fun s : Run => s ∈ a :: rest ∧ s.span.lo = x) =
            (fun s => s ∈ rest ∧ s.span.lo = x) := by
          funext s
          apply propext
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hs|hs,he⟩
            · subst s
              exact (hx he.symm).elim
            · exact ⟨hs,he⟩
          · exact fun h => ⟨Or.inr h.1,h.2⟩
        rw [eq]
        exact ih.1
    · simp [bucket,ih.2,Nat.succ_mul,Nat.add_assoc]

def line (b : Buckets) : ℕ → ℕ → Option Run → List Edge × ℕ
  | 0, _, _ => ([],1)
  | k+1, x, old =>
    let q := better old (b x)
    let r := line b k (x+1) q
    let es := match q with
      | none => r.1
      | some s => if x < s.span.hi then ⟨x,x+1,s.label⟩ :: r.1 else r.1
    (es,r.2+14)

def Sound (A : List Label) (e : Edge) :=
  e.label ∈ A ∧ e.label.has e.u ∧ e.label.has e.v

def Joins (es : List Edge) (x y : ℕ) := ∃ a, (⟨x,y,a⟩ : Edge) ∈ es

def Covers (ss : List Run) (x k : ℕ) (es : List Edge) : Prop :=
  ∀ s ∈ ss, ∀ y, x ≤ y → y < x+k → s.span.lo ≤ y → y < s.span.hi → Joins es y (y+1)

lemma line_size (b : Buckets) (k x : ℕ) (old : Option Run) :
    (line b k x old).1.length ≤ k ∧ (line b k x old).2 = 1+k*14 := by
  induction k generalizing x old with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ k ih =>
    obtain ⟨hl,hc⟩ := ih (x+1) (better old (b x))
    rw [line]
    dsimp only
    refine ⟨?_,by rw [hc,Nat.succ_mul]; omega⟩
    split
    · exact hl.trans (Nat.le_succ _)
    · split
      · exact Nat.succ_le_succ hl
      · exact hl.trans (Nat.le_succ _)

lemma span_mem (A : List Label) (s : Run) (hs : s ∈ runs A)
    (x : ℕ) (hx : s.span.has x) : s.label.has x := by
  rcases ((runs_spec A s).mp hs).2 with he | he
  · exact Or.inl (he ▸ hx)
  · exact Or.inr (he ▸ hx)

lemma line_spec (A : List Label) (k x : ℕ) (old : Option Run)
    (ho : Best (fun s => s ∈ runs A ∧ s.span.lo < x) old) :
    (∀ e ∈ (line (bucket (runs A)).1 k x old).1, Sound A e) ∧
    Covers (runs A) x k (line (bucket (runs A)).1 k x old).1 := by
  induction k generalizing x old with
  | zero =>
    refine ⟨fun _ h => (List.not_mem_nil h).elim,?_⟩
    intro s hs y hy hy'
    omega
  | succ k ih =>
    let b := (bucket (runs A)).1
    let q := better old (b x)
    let tail := (line b k (x+1) q).1
    let out := (line b (k+1) x old).1
    have splitOut : out = (match q with
      | none => tail
      | some r => if x < r.span.hi then ⟨x,x+1,r.label⟩ :: tail else tail) := rfl
    have hq : Best (fun s => s ∈ runs A ∧ s.span.lo < x+1) q := by
      apply combine ho (bucket_spec (runs A) x).1
      intro s
      constructor
      · rintro ⟨hs,hl⟩
        by_cases he : s.span.lo = x
        · exact Or.inr ⟨hs,he⟩
        · exact Or.inl ⟨hs,by omega⟩
      · rintro (⟨hs,hl⟩|⟨hs,hl⟩) <;> exact ⟨hs,by omega⟩
    obtain ⟨hs,hc⟩ := ih (x+1) q hq
    have incl : ∀ e ∈ tail, e ∈ out := by
      intro e he
      rw [splitOut]
      cases hq' : q with
      | none => exact he
      | some r =>
        dsimp only
        split
        · exact List.mem_cons_of_mem _ he
        · exact he
    change (∀ e ∈ out, Sound A e) ∧ Covers (runs A) x (k+1) out
    constructor
    · intro e he
      rw [splitOut] at he
      cases h : q with
      | none =>
        rw [h] at he
        exact hs _ he
      | some r =>
        rw [h] at he hq
        have hr := hq.1.1
        have hl := hq.1.2
        dsimp only at he
        split at he
        next hgt =>
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨((runs_spec _ _).mp hr).1,
              span_mem A r hr x ⟨by omega,by omega⟩,
              span_mem A r hr (x+1) ⟨by omega,by omega⟩⟩
          · exact hs _ he
        next => exact hs _ he
    · intro s hmem y hxy hy hl hu
      by_cases he : y = x
      · subst y
        have hp : s ∈ runs A ∧ s.span.lo < x+1 := ⟨hmem,by omega⟩
        rw [splitOut]
        cases h : q with
        | none =>
          rw [h] at hq
          exact (hq s hp).elim
        | some r =>
          rw [h] at hq
          have h' := hq.2 s hp
          have hr : x < r.span.hi := hu.trans_le h'
          exact ⟨r.label,by simp [hr]⟩
      · obtain ⟨a,ha⟩ := hc s hmem y (by omega) (by omega) hl hu
        exact ⟨a,incl _ ha⟩

def bridges : List Label → List Edge → List Edge × ℕ
  | [], es => (es,1)
  | a :: rest, es =>
    let r := bridges rest es
    (⟨a.left.lo,a.right.lo,a⟩::r.1,r.2+7)

lemma bridges_spec (A : List Label) (es : List Edge) :
    (bridges A es).1 = A.map (fun a => (⟨a.left.lo,a.right.lo,a⟩ : Edge)) ++ es ∧
    (bridges A es).2 = 1+A.length*7 := by
  induction A with
  | nil => exact ⟨rfl,rfl⟩
  | cons a rest ih => simp [bridges,ih.1,ih.2,Nat.succ_mul,Nat.add_assoc]

def sparse (d : ℕ) (A : List Label) : List Edge × ℕ :=
  let t := bucket (runs A)
  let r := line t.1 d 0 none
  let z := bridges A r.1
  (z.1,t.2+r.2+z.2)

lemma sparse_shape (d : ℕ) (A : List Label) :
    (sparse d A).1.length ≤ d+A.length ∧ (sparse d A).2 = 3+A.length*27+d*14 ∧
    (∀ e ∈ (sparse d A).1, Sound A e) ∧
    Covers (runs A) 0 d (sparse d A).1 ∧
    ∀ a ∈ A, Joins (sparse d A).1 a.left.lo a.right.lo := by
  let b := (bucket (runs A)).1
  let es := (line b d 0 none).1
  obtain ⟨hl,hc⟩ := line_size b d 0 none
  obtain ⟨hs,hu⟩ := line_spec A d 0 none (fun _ h => Nat.not_lt_zero _ h.2)
  have hb := (bucket_spec (runs A) 0).2
  rw [runs_length] at hb
  have he := (bridges_spec A es).1
  have hw := (bridges_spec A es).2
  change (bridges A es).1.length ≤ _ ∧
    (bucket (runs A)).2+(line b d 0 none).2+(bridges A es).2 = _ ∧
    (∀ e ∈ (bridges A es).1, Sound A e) ∧ Covers (runs A) 0 d (bridges A es).1 ∧
    ∀ a ∈ A, Joins (bridges A es).1 a.left.lo a.right.lo
  rw [he,List.length_append,List.length_map]
  change es.length ≤ d at hl
  refine ⟨by omega,?_,?_,?_,?_⟩
  · rw [hc,hb,hw]
    omega
  · intro e h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact ⟨ha,Or.inl ⟨le_rfl,a.left.ordered⟩,Or.inr ⟨le_rfl,a.right.ordered⟩⟩
    · exact hs _ h
  · intro s hs' y hy hy' hlo hhi
    obtain ⟨a,ha⟩ := hu s hs' y hy hy' hlo hhi
    exact ⟨a,List.mem_append_right _ ha⟩
  · intro a ha
    exact ⟨a,List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩

end PersistentPhylogeny.SparseGraph
