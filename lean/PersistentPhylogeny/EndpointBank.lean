module

public import PersistentPhylogeny.Adjacency

@[expose] public section

/-! Two endpoint banks, directly addressed by position. An occurrence
of a label gets its position in the discovery list as tag, even if it is
a repeat. Both endpoints of a singleton run are kept. -/
namespace PersistentPhylogeny.EndpointBank

open SparseGraph Intervals

abbrev Bank := ℕ → List ℕ

def put (x j : ℕ) (b : Bank) : Bank := fun y => if y = x then j :: b y else b y

def collect (f : Span → ℕ) (j : ℕ) : List Label → Bank × ℕ
  | [] => (fun _ => [],1)
  | l :: ls =>
    let b := collect f (j+1) ls
    (put (f l.left) j (put (f l.right) j b.1),b.2+15)

lemma collect_cost (f : Span → ℕ) (j : ℕ) (ls : List Label) :
    (collect f j ls).2 = 1+15*ls.length := by
  induction ls generalizing j with
  | nil => rfl
  | cons l ls ih =>
    simp only [collect,ih,List.length_cons]
    omega

def pulse (j i : ℕ) : ℤ := if j < i then 1 else 0

def level : List ℕ → ℕ → ℤ
  | [], _ => 0
  | j :: js, i => pulse j i + level js i

lemma push_level (x j : ℕ) (b : Bank) (y i : ℕ) :
    level (put x j b y) i = (if y = x then pulse j i else 0) + level (b y) i := by
  by_cases h : y = x <;> simp [put,h,level]

def live (s : Span) (x j i : ℕ) : ℤ :=
  if s.lo < x ∧ x ≤ s.hi then pulse j i else 0

def atRow (s : Span) (x j i : ℕ) : ℤ :=
  if s.lo ≤ x ∧ x ≤ s.hi then pulse j i else 0

lemma start (s : Span) (x j i : ℕ) :
    live s x j i + (if x = s.lo then pulse j i else 0) = atRow s x j i := by
  have := s.ordered
  unfold live atRow
  split_ifs <;> omega

lemma finish (s : Span) (x j i : ℕ) :
    atRow s x j i - (if x = s.hi then pulse j i else 0) = live s (x+1) j i := by
  have := s.ordered
  unfold live atRow
  split_ifs <;> omega

def depth (f : Span → ℕ → ℕ → ℕ → ℤ) (x j : ℕ) : List Label → ℕ → ℤ
  | [], _ => 0
  | l :: ls, i => f l.left x j i + f l.right x j i + depth f x (j+1) ls i

lemma start_depth (x j : ℕ) (ls : List Label) (i : ℕ) :
    depth live x j ls i + level ((collect Span.lo j ls).1 x) i = depth atRow x j ls i := by
  induction ls generalizing j with
  | nil => rfl
  | cons l ls ih =>
    simp only [depth,collect,push_level]
    have ha := start l.left x j i
    have hb := start l.right x j i
    have hc := ih (j+1)
    omega

lemma end_depth (x j : ℕ) (ls : List Label) (i : ℕ) :
    depth atRow x j ls i - level ((collect Span.hi j ls).1 x) i =
      depth live (x+1) j ls i := by
  induction ls generalizing j with
  | nil => rfl
  | cons l ls ih =>
    simp only [depth,collect,push_level]
    have ha := finish l.left x j i
    have hb := finish l.right x j i
    have hc := ih (j+1)
    omega

lemma depth_zero (j : ℕ) (ls : List Label) : depth live 0 j ls = fun _ => 0 := by
  funext i
  induction ls generalizing j with
  | nil => rfl
  | cons l ls ih => simp [depth,live,ih]

lemma increasing (x j k : ℕ) (ls : List Label) :
    Mono 0 k (depth live x j ls) ∧ Mono 0 k (depth atRow x j ls) := by
  have p : ∀ j i r, i ≤ r → 0 ≤ pulse j i ∧ pulse j i ≤ pulse j r := by
    intro a b c h
    unfold pulse
    split_ifs <;> omega
  induction ls generalizing j with
  | nil => exact ⟨fun _ _ _ _ _ => ⟨le_rfl,le_rfl⟩,fun _ _ _ _ _ => ⟨le_rfl,le_rfl⟩⟩
  | cons l ls ih =>
    constructor
    · intro i r hi hir hr
      have h := (ih (j+1)).1 i r hi hir hr
      have h' := p j i r hir
      simp only [depth,live]
      split_ifs <;> omega
    · intro i r hi hir hr
      have h := (ih (j+1)).2 i r hi hir hr
      have h' := p j i r hir
      simp only [depth,atRow]
      split_ifs <;> omega

lemma row_nonneg (s : Span) (x j i : ℕ) : 0 ≤ atRow s x j i := by
  unfold atRow pulse
  split_ifs <;> omega

lemma row_zero (s : Span) (x j i : ℕ) :
    atRow s x j i = 0 ↔ j ≥ i ∨ ¬ s.has x := by
  unfold atRow pulse Span.has
  split_ifs <;> omega

lemma depth_clear (x j i : ℕ) (ls : List Label) :
    depth atRow x j ls i = 0 ↔ ∀ a ∈ ls.take (i-j), ¬ a.has x := by
  induction ls generalizing j with
  | nil => simp [depth]
  | cons l ls ih =>
    have hl := row_nonneg l.left x j i
    have hr := row_nonneg l.right x j i
    have hn := ((increasing x (j+1) i ls).2 i i (Nat.zero_le _) le_rfl le_rfl).1
    have he : depth atRow x j (l::ls) i = 0 ↔
        atRow l.left x j i = 0 ∧ atRow l.right x j i = 0 ∧ depth atRow x (j+1) ls i = 0 := by
      rw [depth]
      omega
    rw [he,row_zero,row_zero,ih]
    by_cases h : j < i
    · rw [show i-j = i-(j+1)+1 by omega,List.take_succ_cons,List.forall_mem_cons]
      simp only [Label.has,not_or,not_le.mpr h,false_or,and_assoc]
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h),
        show i-(j+1) = 0 by omega,Nat.le_of_not_gt h]

/-- A predicate on tags lets one count total traffic and traffic
within any surviving index range using the same charging argument. -/
def traffic (p : ℕ → Bool) (b : Bank) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => ((b x).filter p).length + traffic p b (x+1) d

lemma put_traffic (p : ℕ → Bool) (y j : ℕ) (b : Bank) (x d : ℕ) :
    traffic p (put y j b) x d =
      traffic p b x d + if x ≤ y ∧ y < x+d ∧ p j then 1 else 0 := by
  induction d generalizing x with
  | zero => simp [traffic]; omega
  | succ d ih =>
    rw [traffic,traffic,ih]
    by_cases h : x = y
    · subst y
      simp only [put,↓reduceIte,List.filter_cons]
      cases p j
      · simp
      · simp; omega
    · have e : put y j b x = b x := by simp [put, h]
      rw [e]
      cases p j
      · simp
      · simp; split_ifs <;> omega

def window (a b j : ℕ) := decide (a ≤ j ∧ j < b)

lemma window_bound (f : Span → ℕ) (j : ℕ) (ls : List Label) (x d a b : ℕ) :
    traffic (window a b) (collect f j ls).1 x d ≤ 2*(min b (j+ls.length)-max a j) := by
  induction ls generalizing j with
  | nil =>
    have hz : ∀ y t, traffic (window a b) (fun _ => []) y t = 0 := by
      intro y t
      induction t generalizing y with
      | zero => rfl
      | succ t ht => simp [traffic,ht]
    rw [collect]
    exact (hz x d).trans_le (Nat.zero_le _)
  | cons l ls ih =>
    have h := ih (j+1)
    simp only [collect,put_traffic,window,decide_eq_true_eq,List.length_cons] at h ⊢
    split_ifs <;> omega

lemma total_bound (f : Span → ℕ) (j : ℕ) (ls : List Label) (x d : ℕ) :
    traffic (fun _ => true) (collect f j ls).1 x d ≤ 2*ls.length := by
  induction ls generalizing j with
  | nil =>
    have hz : ∀ y t, traffic (fun _ => true) (fun _ => []) y t = 0 := by
      intro y t
      induction t generalizing y with
      | zero => rfl
      | succ t ht => simp [traffic,ht]
    exact (hz x d).trans_le (Nat.zero_le _)
  | cons l ls ih =>
    have h := ih (j+1)
    simp only [collect,put_traffic,List.length_cons] at h ⊢
    split_ifs <;> omega

end PersistentPhylogeny.EndpointBank
