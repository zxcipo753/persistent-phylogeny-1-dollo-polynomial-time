module

public import PersistentPhylogeny.EndpointBank

@[expose] public section

/-! At a position, first open the intervals that start there, count a
unit gap, then close the intervals that end there. A mark with tag k
delimits the gap. The initial trim deletes all these extra marks. -/
namespace PersistentPhylogeny.EndpointBank

open SparseGraph Intervals

def block (c : ℤ) : List ℕ → List Mark → List Mark
  | [], es => es
  | j :: js, es => ⟨j,c,0⟩ :: block c js es

def applyBlock (c : ℤ) (js : List ℕ) (p : ℕ → ℤ) (i : ℕ) := p i + c * level js i

lemma block_cons (c : ℤ) (j : ℕ) (js : List ℕ) (p : ℕ → ℤ) :
    applyBlock c (j::js) p = applyBlock c js (add ⟨j,c,0⟩ p) := by
  funext i
  simp only [applyBlock,level,add,bump,pulse,mul_add]
  split <;> simp [add_assoc]

lemma block_nil (c : ℤ) (p : ℕ → ℤ) : applyBlock c [] p = p := by
  funext i
  simp [applyBlock,level]

lemma block_sweep (c : ℤ) (js : List ℕ) (es : List Mark) (p : ℕ → ℤ) (i : ℕ) :
    (sweep i (block c js es) (p i)).1 = (sweep i es (applyBlock c js p i)).1 := by
  induction js generalizing p with
  | nil => rw [block,block_nil]
  | cons j js ih =>
    rw [block,block_cons,sweep]
    have hw : ∀ d, weight d 0 = 0 := fun d => by simp [weight]
    simp only [hw,Nat.zero_add]
    exact ih (add ⟨j,c,0⟩ p)

lemma open_order (k : ℕ) (js : List ℕ) (es : List Mark) (p : ℕ → ℤ)
    (h : Mono 0 k p) (ho : Ordered 0 k es (applyBlock 1 js p)) :
    Ordered 0 k (block 1 js es) p := by
  induction js generalizing p with
  | nil => rwa [block_nil] at ho
  | cons j js ih =>
    rw [block_cons] at ho
    have ha : Mono 0 k (add ⟨j,1,0⟩ p) := by
      intro i r hi hir hr
      have := h i r hi hir hr
      simp only [add,bump]
      split_ifs <;> omega
    exact ⟨ha,ih _ ha ho⟩

lemma close_order (k : ℕ) (js : List ℕ) (es : List Mark) (p : ℕ → ℤ)
    (h : Mono 0 k (applyBlock (-1) js p)) (ho : Ordered 0 k es (applyBlock (-1) js p)) :
    Mono 0 k p ∧ Ordered 0 k (block (-1) js es) p := by
  induction js generalizing p with
  | nil =>
    rw [block_nil] at h ho
    exact ⟨h,ho⟩
  | cons j js ih =>
    rw [block_cons] at h ho
    obtain ⟨ha,hb⟩ := ih _ h ho
    refine ⟨?_,ha,hb⟩
    intro i r hi hir hr
    have hc := ha i r hi hir hr
    simp only [add,bump] at hc
    split_ifs at hc <;> omega

def tick (k : ℕ) : Mark := ⟨k,0,1⟩

lemma tick_add (k : ℕ) (p : ℕ → ℤ) : add (tick k) p = p := by
  funext i
  by_cases h : k < i <;> simp [add,tick,bump,h]

def emit (l r : Bank) (k x : ℕ) : ℕ → List Mark
  | 0 => []
  | d+1 => block 1 (l x) (tick k :: block (-1) (r x) (emit l r k (x+1) d))

def events (j k x d : ℕ) (ls : List Label) :=
  emit (collect Span.lo j ls).1 (collect Span.hi j ls).1 k x d

lemma step_open (x j : ℕ) (ls : List Label) :
    applyBlock 1 ((collect Span.lo j ls).1 x) (depth live x j ls) = depth atRow x j ls := by
  funext i
  rw [applyBlock,one_mul,start_depth]

lemma step_close (x j : ℕ) (ls : List Label) :
    applyBlock (-1) ((collect Span.hi j ls).1 x) (depth atRow x j ls) =
      depth live (x+1) j ls := by
  funext i
  rw [applyBlock,neg_one_mul,← sub_eq_add_neg,end_depth]

lemma valid_events (j k x d : ℕ) (ls : List Label) :
    Ordered 0 k (events j k x d ls) (depth live x j ls) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    obtain ⟨ha,hb⟩ := increasing x j k ls
    rw [events,emit]
    apply open_order _ _ _ _ ha
    rw [step_open,Ordered,tick_add]
    refine ⟨hb,(close_order _ _ _ _ ?_ ?_).2⟩
    · rw [step_close]
      exact (increasing (x+1) j k ls).1
    · rw [step_close]
      exact ih (x+1)

/-- Direct specification on the first i labels. -/
def gaps (ls : List Label) (i x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 =>
    (if (ls.take i).any (fun a => decide (a.left.lo ≤ x ∧ x ≤ a.left.hi ∨
      a.right.lo ≤ x ∧ x ≤ a.right.hi)) then 0 else 1) + gaps ls i (x+1) d

lemma unit_weight (ls : List Label) (i x : ℕ) :
    weight (depth atRow x 0 ls i) 1 =
      if (ls.take i).any (fun a => decide (a.left.lo ≤ x ∧ x ≤ a.left.hi ∨
        a.right.lo ≤ x ∧ x ≤ a.right.hi)) then 0 else 1 := by
  have h : depth atRow x 0 ls i = 0 ↔
      ¬ (ls.take i).any (fun a => decide (a.left.lo ≤ x ∧ x ≤ a.left.hi ∨
        a.right.lo ≤ x ∧ x ≤ a.right.hi)) = true := by
    rw [depth_clear]
    simp only [Nat.sub_zero,List.any_eq_true,decide_eq_true_eq,not_exists,not_and,
      Label.has,Span.has]
  rw [weight]
  by_cases h1 : depth atRow x 0 ls i = 0
  · have h2 := Bool.eq_false_iff.mpr (h.mp h1)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  · have h2 : (ls.take i).any (fun a => decide (a.left.lo ≤ x ∧ x ≤ a.left.hi ∨
      a.right.lo ≤ x ∧ x ≤ a.right.hi)) = true := Classical.byContradiction (mt h.mpr h1)
    simp only [h1, h2, ↓reduceIte]

lemma raw_gaps (ls : List Label) (i k x d : ℕ) :
    (sweep i (events 0 k x d ls) (depth live x 0 ls i)).1 = gaps ls i x d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [events,emit,block_sweep,step_open,sweep]
    have he : depth atRow x 0 ls i + bump (tick k) i = depth atRow x 0 ls i :=
      congrFun (tick_add k (depth atRow x 0 ls)) i
    simp only [he]
    rw [block_sweep,step_close,gaps]
    exact congrArg₂ Nat.add (unit_weight ls i x) (ih (x+1))

lemma block_count (c : ℤ) (js : List ℕ) (es : List Mark) (a b : ℕ) :
    Count a b (block c js es) = (js.filter (window a b)).length + Count a b es := by
  induction js with
  | nil => simp [block]
  | cons j js ih =>
    unfold Count at ih ⊢
    simp only [block,List.filter_cons,keep,window] at ih ⊢
    by_cases h : a ≤ j ∧ j < b
    · simp [h,ih]; omega
    · simp [h,ih]

lemma emit_count (l r : Bank) (k x d a b : ℕ) (hb : b ≤ k) :
    Count a b (emit l r k x d) = traffic (window a b) l x d + traffic (window a b) r x d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    have h : ∀ es, Count a b (tick k :: es) = Count a b es := by
      intro es
      simp [Count,keep,tick,Nat.not_lt.mpr hb]
    rw [emit,block_count,h,block_count,ih,traffic,traffic]
    omega

lemma block_length (c : ℤ) (js : List ℕ) (es : List Mark) :
    (block c js es).length = js.length + es.length := by
  induction js with
  | nil => simp [block]
  | cons j js ih =>
    rw [block,List.length_cons,List.length_cons,ih]
    omega

lemma emit_length (l r : Bank) (k x d : ℕ) :
    (emit l r k x d).length =
      d + traffic (fun _ => true) l x d + traffic (fun _ => true) r x d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [emit,block_length,List.length_cons,block_length,ih,traffic,traffic]
    have h : ∀ js : List ℕ, js.filter (fun _ => true) = js := by
      intro js
      induction js with
      | nil => rfl
      | cons j js h => simp [h]
    rw [h,h]
    omega

end PersistentPhylogeny.EndpointBank
