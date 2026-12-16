module

public import PersistentPhylogeny.Decision
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! Endpoint arrays in increasing position order. Each event carries
the weight of the gap to its right. A separate leading gap avoids special
sentinel tags. Tied events have zero intervening weight. -/
namespace PersistentPhylogeny.Intervals

structure Mark where
  tag : ℕ
  delta : ℤ
  gap : ℕ

def bump (e : Mark) (i : ℕ) : ℤ := if e.tag < i then e.delta else 0

def add (e : Mark) (p : ℕ → ℤ) (i : ℕ) : ℤ := p i + bump e i

def weight (d : ℤ) (w : ℕ) := if d = 0 then w else 0

/-- Number of uncovered positions and number of events actually read. -/
def sweep (i : ℕ) : List Mark → ℤ → ℕ × ℕ
  | [], _ => (0,0)
  | e :: es, d =>
    let u := d + bump e i
    let r := sweep i es u
    (weight u e.gap + r.1, r.2 + 1)

lemma sweep_cost (i : ℕ) (es : List Mark) (d : ℤ) :
    (sweep i es d).2 = es.length := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih => simp only [sweep,ih,List.length_cons]

structure Trim where
  lead : ℕ
  rest : List Mark
  visits : ℕ

def keep (a b : ℕ) (e : Mark) : Bool := decide (a ≤ e.tag ∧ e.tag < b)

/-- Drop all tags outside [a,b). Accumulate the depth of the permanently
accepted prefix. A deleted gap flows to its immediate surviving left neighbor. -/
def trim (a b : ℕ) : List Mark → ℤ → Trim
  | [], _ => ⟨0,[],0⟩
  | e :: es, u =>
    let d := u + bump e a
    let r := trim a b es d
    let g := weight d e.gap + r.lead
    if keep a b e then ⟨0,{e with gap := g} :: r.rest,r.visits + 1⟩
    else ⟨g,r.rest,r.visits + 1⟩

lemma trim_cost (a b : ℕ) (es : List Mark) (d : ℤ) :
    (trim a b es d).visits = es.length := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih =>
    rw [trim]
    split <;> simp only [ih,List.length_cons]

lemma keep_gap (a b : ℕ) (e : Mark) (w : ℕ) : keep a b {e with gap := w} = keep a b e := rfl

def Count (a b : ℕ) (es : List Mark) := (es.filter (keep a b)).length

def Sparse (lo hi : ℕ) (es : List Mark) : Prop :=
  es.length = Count lo hi es ∧ ∀ a b, a ≤ b → Count a b es ≤ 4 * (b-a)

lemma trim_count (a b : ℕ) (es : List Mark) (d : ℤ) :
    let r := (trim a b es d).rest
    r.length = Count a b es ∧ r.length = Count a b r ∧
      ∀ x y, Count x y r ≤ Count x y es := by
  induction es generalizing d with
  | nil => exact ⟨rfl,rfl,fun _ _ => le_rfl⟩
  | cons e es ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih (d + bump e a)
    dsimp only
    rw [trim]
    cases h : keep a b e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_,h₂,?_⟩
      · simpa only [Count,List.filter_cons,h,Bool.false_eq_true,↓reduceIte] using h₁
      · intro x y
        have ht := h₃ x y
        unfold Count at ht ⊢
        rw [List.filter_cons]
        split
        · rw [List.length_cons]; omega
        · exact ht
    · simp only [↓reduceIte]
      refine ⟨?_,?_,?_⟩
      · simpa only [Count,List.filter_cons,h,↓reduceIte,List.length_cons] using
          congrArg Nat.succ h₁
      · unfold Count at h₂ ⊢
        simp only [List.filter_cons, keep_gap a b e, h, ↓reduceIte,
          List.length_cons,List.length_cons,h₂]
      · intro x y
        have ht := h₃ x y
        unfold Count at ht ⊢
        rw [List.filter_cons,List.filter_cons]
        cases he : keep x y e
        · simp only [keep_gap, he, Bool.false_eq_true,↓reduceIte]
          exact ht
        · simp only [keep_gap, he,↓reduceIte,List.length_cons]
          exact Nat.succ_le_succ ht

def Mono (lo hi : ℕ) (p : ℕ → ℤ) : Prop :=
  ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → 0 ≤ p i ∧ p i ≤ p j

/-- At a gap the depth for a longer prefix cannot decrease. This is
in particular true of the counts of covering intervals in a sorted array. -/
def Ordered (lo hi : ℕ) : List Mark → (ℕ → ℤ) → Prop
  | [], _ => True
  | e :: es, p => Mono lo hi (add e p) ∧ Ordered lo hi es (add e p)

def shift (p : ℕ → ℤ) (a : ℕ) (i : ℕ) := p i - p a

lemma shift_mono {lo hi a b : ℕ} {p : ℕ → ℤ}
    (ha : lo ≤ a) (hb : b ≤ hi) (h : Mono lo hi p) : Mono a b (shift p a) := by
  intro i j hai hij hjb
  have h₁ := (h a i ha hai (by omega)).2
  have h₂ := (h i j (by omega) hij (by omega)).2
  unfold shift
  omega

lemma sweep_anti {lo hi i j : ℕ} {es : List Mark} {p : ℕ → ℤ}
    (h : Ordered lo hi es p) (hi' : lo ≤ i) (hij : i ≤ j) (hj : j ≤ hi) :
    (sweep j es (p j)).1 ≤ (sweep i es (p i)).1 := by
  induction es generalizing p with
  | nil => exact le_rfl
  | cons e es ih =>
    obtain ⟨hm,ho⟩ := (show Mono lo hi (add e p) ∧ Ordered lo hi es (add e p) from h)
    have hu := hm i j hi' hij hj
    change weight (add e p j) e.gap + (sweep j es (add e p j)).1 ≤
      weight (add e p i) e.gap + (sweep i es (add e p i)).1
    refine Nat.add_le_add ?_ (ih ho)
    unfold weight
    split <;> split <;> omega

lemma weight_shift {d u : ℤ} (hd : 0 ≤ d) (hu : d ≤ u) (a b : ℕ) :
    weight u a + weight (u-d) b = weight (u-d) (weight d a + b) := by
  unfold weight
  split_ifs <;> omega

/-- The pruning proof quantifies over every surviving threshold. -/
theorem trim_correct {lo hi a b : ℕ} (ha : lo ≤ a) (hb : b ≤ hi)
    (es : List Mark) (p : ℕ → ℤ) (ho : Ordered lo hi es p) :
    let r := trim a b es (p a)
    Ordered a b r.rest (shift p a) ∧
    ∀ i, a ≤ i → i ≤ b →
      (sweep i es (p i)).1 =
        weight (shift p a i) r.lead + (sweep i r.rest (shift p a i)).1 := by
  induction es generalizing p with
  | nil =>
    refine ⟨trivial,?_⟩
    intro i _ _
    simp [trim,sweep,weight]
  | cons e es ih =>
    obtain ⟨hm,ht⟩ := (show Mono lo hi (add e p) ∧ Ordered lo hi es (add e p) from ho)
    obtain ⟨hgood,heval⟩ := ih (add e p) ht
    let r := trim a b es (add e p a)
    let g := weight (add e p a) e.gap + r.lead
    have aux : ∀ i, a ≤ i → i ≤ b →
        (sweep i (e :: es) (p i)).1 =
          weight (shift (add e p) a i) g + (sweep i r.rest (shift (add e p) a i)).1 := by
      intro i hai hib
      have hle := hm a i ha hai (by omega)
      change weight (add e p i) e.gap + (sweep i es (add e p i)).1 = _
      rw [heval i hai hib, ← Nat.add_assoc]
      unfold shift
      rw [weight_shift hle.1 hle.2]
    cases he : keep a b e
    · have h' : ¬ (a ≤ e.tag ∧ e.tag < b) := by simpa [keep] using he
      have heq : ∀ i, a ≤ i → i ≤ b → shift (add e p) a i = shift p a i := by
        intro i hai hib
        simp only [shift,add,bump]
        split_ifs <;> omega
      have cut : trim a b (e :: es) (p a) = ⟨g,r.rest,r.visits+1⟩ := by
        simp only [trim, add, he, Bool.false_eq_true, ↓reduceIte, g, r]
      rw [cut]
      refine ⟨?_,?_⟩
      · have transfer : ∀ (xs : List Mark) (f f' : ℕ → ℤ),
            (∀ i, a ≤ i → i ≤ b → f i = f' i) →
            Ordered a b xs f → Ordered a b xs f' := by
          intro xs
          induction xs with
          | nil => exact fun _ _ _ _ => trivial
          | cons t ts ind =>
            intro f f' hf h
            rw [Ordered] at h ⊢
            have he' : ∀ i, a ≤ i → i ≤ b → add t f i = add t f' i := by
              intro i hi' hi''
              rw [add,add,hf i hi' hi'']
            refine ⟨?_,ind _ _ he' h.2⟩
            intro i j h₁ h₂ h₃
            rw [← he' i h₁ (by omega),← he' j (by omega) h₃]
            exact h.1 _ _ h₁ h₂ h₃
        exact transfer r.rest _ _ heq hgood
      · intro i hai hib
        exact (aux i hai hib).trans (by rw [heq i hai hib])
    · have he' : a ≤ e.tag ∧ e.tag < b := of_decide_eq_true he
      let e' := {e with gap := g}
      have heq : add e' (shift p a) = shift (add e p) a := by
        funext i
        simp only [shift, add, e', bump, Nat.not_lt.mpr he'.1, ↓reduceIte]
        omega
      have cut : trim a b (e :: es) (p a) = ⟨0,e' :: r.rest,r.visits+1⟩ := by
        simp only [trim, add, he, ↓reduceIte, e', g, r]
      rw [cut]
      refine ⟨?_,?_⟩
      · change Ordered a b (e' :: r.rest) (shift p a)
        rw [Ordered, heq]
        exact ⟨shift_mono ha hb hm,hgood⟩
      · intro i hai hib
        change _ = weight (shift p a i) 0 +
          (weight (add e' (shift p a) i) g + (sweep i r.rest (add e' (shift p a) i)).1)
        rw [heq, show weight (shift p a i) 0 = 0 by simp [weight], Nat.zero_add]
        exact aux i hai hib

def misses (es : List Mark) (g i : ℕ) := g + (sweep i es 0).1

lemma trim_range {lo hi a b : ℕ} (ha : lo ≤ a) (hb : b ≤ hi)
    (es : List Mark) (g : ℕ) (ho : Ordered lo hi es (fun _ => 0)) (hs : Sparse lo hi es) :
    let r := trim a b es 0
    Ordered a b r.rest (fun _ => 0) ∧ Sparse a b r.rest ∧
    ∀ i, a ≤ i → i ≤ b → misses es g i = misses r.rest (g + r.lead) i := by
  obtain ⟨ho',he⟩ := trim_correct ha hb es (fun _ => 0) ho
  obtain ⟨_,hc,hle⟩ := trim_count a b es 0
  have hsh : shift (fun _ => 0) a = fun _ => 0 := by funext i; simp [shift]
  rw [hsh] at ho'
  refine ⟨ho', ⟨hc,
    fun x y h => (hle x y).trans (hs.2 x y h)⟩,?_⟩
  intro i hai hib
  have h := he i hai hib
  simp only [shift,sub_zero,weight,↓reduceIte] at h
  unfold misses
  rw [h,Nat.add_assoc]

abbrev Search := ℕ → ℕ → List Mark → ℕ → ℕ × ℕ

def halveStep (recur : Search) (lo hi : ℕ) (es : List Mark) (g : ℕ) : ℕ × ℕ :=
  if hi ≤ lo + 1 then (lo,1) else
    let mid := (lo + hi) / 2
    let s := sweep mid es 0
    let range := if g + s.1 ≤ 1 then (lo,mid) else (mid,hi)
    let t := trim range.1 range.2 es 0
    let r := recur range.1 range.2 t.rest (g + t.lead)
    (r.1, 1 + s.2 + t.visits + r.2)

def halve (fuel : ℕ) : Search :=
  Nat.rec (motive := fun _ => Search) (fun lo _ _ _ => (lo,0)) (fun _ => halveStep) fuel

def First (es : List Mark) (g lo hi j : ℕ) : Prop :=
  lo ≤ j ∧ j < hi ∧ misses es g (j+1) ≤ 1 ∧
    ∀ i, lo < i → i ≤ j → 1 < misses es g i

lemma misses_anti {es : List Mark} {lo hi : ℕ} (ho : Ordered lo hi es (fun _ => 0))
    (g : ℕ) {i j : ℕ} (hi' : lo ≤ i) (hij : i ≤ j) (hj : j ≤ hi) :
    misses es g j ≤ misses es g i := Nat.add_le_add_left (sweep_anti ho hi' hij hj) g

theorem halve_spec (fuel lo hi : ℕ) (es : List Mark) (g : ℕ) (hlt : lo < hi)
    (hf : hi-lo ≤ fuel) (ho : Ordered lo hi es (fun _ => 0)) (hs : Sparse lo hi es)
    (hh : misses es g hi ≤ 1) :
    First es g lo hi (halve fuel lo hi es g).1 ∧ (halve fuel lo hi es g).2 ≤ 27 * (hi-lo) := by
  induction fuel generalizing lo hi es g with
  | zero => omega
  | succ k ih =>
    have hsize : es.length ≤ 4*(hi-lo) := hs.1.trans_le (hs.2 _ _ hlt.le)
    change First es g lo hi (halveStep (halve k) lo hi es g).1 ∧
      (halveStep (halve k) lo hi es g).2 ≤ _
    unfold halveStep
    by_cases h : hi ≤ lo+1
    · simp only [h, ↓reduceIte]
      have eq : lo+1 = hi := by omega
      exact ⟨⟨le_rfl,hlt,eq.symm ▸ hh,fun _ h₁ h₂ => (Nat.not_lt.mpr h₂ h₁).elim⟩,
        show 1 ≤ 27 * (hi-lo) by omega⟩
    simp only [h, ↓reduceIte]
    let mid := (lo + hi) / 2
    have h₁ : lo < mid := by unfold mid; omega
    have h₂ : mid < hi := by unfold mid; omega
    by_cases hp : g + (sweep mid es 0).1 ≤ 1
    · let t := trim lo mid es 0
      let r := halve k lo mid t.rest (g+t.lead)
      obtain ⟨ho',hs',he⟩ := trim_range le_rfl h₂.le es g ho hs
      have hx : misses t.rest (g+t.lead) mid ≤ 1 := (he mid h₁.le le_rfl) ▸
        (show misses es g mid ≤ 1 from hp)
      have hy : First t.rest (g+t.lead) lo mid r.1 ∧ r.2 ≤ 27 * (mid-lo) :=
        ih lo mid _ _ h₁ (by omega) ho' hs' hx
      have hp' : g + (sweep ((lo + hi) / 2) es 0).1 ≤ 1 := hp
      simp only [hp', ↓reduceIte]
      change First es g lo hi r.1 ∧ 1 + (sweep mid es 0).2 + t.visits + r.2 ≤ _
      obtain ⟨⟨ha,hb,hc,hd⟩,hw⟩ := hy
      refine ⟨⟨ha,lt_trans hb h₂,?_,?_⟩,?_⟩
      · rw [he (r.1+1) (by omega) (by omega)]
        exact hc
      · intro i hi' hij
        rw [he i hi'.le (by omega)]
        exact hd _ hi' hij
      · have ht : t.visits = es.length := trim_cost _ _ _ _
        rw [sweep_cost,ht]
        have hm : 2*mid ≤ lo+hi := by unfold mid; omega
        omega
    · let t := trim mid hi es 0
      let r := halve k mid hi t.rest (g+t.lead)
      obtain ⟨ho',hs',he⟩ := trim_range h₁.le le_rfl es g ho hs
      have hx : misses t.rest (g+t.lead) hi ≤ 1 := (he hi h₂.le le_rfl) ▸ hh
      have hy : First t.rest (g+t.lead) mid hi r.1 ∧ r.2 ≤ 27 * (hi-mid) :=
        ih mid hi _ _ h₂ (by omega) ho' hs' hx
      have hp' : ¬ (g + (sweep ((lo + hi) / 2) es 0).1 ≤ 1) := hp
      simp only [hp', ↓reduceIte]
      change First es g lo hi r.1 ∧ 1 + (sweep mid es 0).2 + t.visits + r.2 ≤ _
      obtain ⟨⟨ha,hb,hc,hd⟩,hw⟩ := hy
      refine ⟨⟨le_trans h₁.le ha,hb,?_,?_⟩,?_⟩
      · rw [he (r.1+1) (by omega) (by omega)]
        exact hc
      · intro i hi' hij
        by_cases hx' : mid < i
        · rw [he i hx'.le (by omega)]
          exact hd _ hx' hij
        · have hmid : 1 < misses es g mid := Nat.lt_of_not_ge hp
          exact lt_of_lt_of_le hmid (misses_anti ho g hi'.le (by omega) h₂.le)
      · have ht : t.visits = es.length := trim_cost _ _ _ _
        rw [sweep_cost,ht]
        have hm : lo+hi ≤ 2*mid+1 := by unfold mid; omega
        omega

def firstPrefix (k : ℕ) (es : List Mark) (g : ℕ) : Option ℕ × ℕ :=
  if k = 0 then (none,1) else
    let t := sweep k es 0
    if g + t.1 ≤ 1 then
      let r := halve k 0 k es g
      (some r.1,1+t.2+r.2)
    else (none,1+t.2)

theorem prefix_result (k : ℕ) (es : List Mark) (g : ℕ)
    (ho : Ordered 0 k es (fun _ => 0)) (hs : Sparse 0 k es) :
    let r := firstPrefix k es g
    r.2 ≤ 1 + 31*k ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ k → 1 < misses es g i
    | some j => First es g 0 k j) := by
  have hsize := hs.1.trans_le (hs.2 _ _ (Nat.zero_le k))
  by_cases hk : k = 0
  · subst k
    simp only [firstPrefix, ↓reduceIte, Nat.mul_zero, Nat.add_zero, le_refl, true_and]
    intro i h1 h2; omega
  by_cases hp : g + (sweep k es 0).1 ≤ 1
  · obtain ⟨hf,hw⟩ := halve_spec k 0 k es g (Nat.pos_of_ne_zero hk) (by omega) ho hs hp
    simp only [firstPrefix,hk,hp,↓reduceIte,sweep_cost]
    exact ⟨by omega,hf⟩
  · simp only [firstPrefix,hk,hp,↓reduceIte,sweep_cost]
    exact ⟨by omega,fun i hi hik => lt_of_lt_of_le (Nat.lt_of_not_ge hp)
      (misses_anti ho g hi.le hik le_rfl)⟩

/-- Intervals are convex subsets in the chosen order. Taking the
difference of nested convex sets leaves at most two convex pieces. -/
def Interval {α : Type} (rank : α → ℕ) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, rank x ≤ rank z → rank z ≤ rank y → z ∈ S

def TwoRuns {α : Type} [DecidableEq α] (rank : α → ℕ) (S : Finset α) : Prop :=
  ∃ L R, Interval rank L ∧ Interval rank R ∧ S = L ∪ R

theorem difference {α : Type} [DecidableEq α] {rank : α → ℕ} {A B : Finset α}
    (ha : Interval rank A) (hb : Interval rank B) : TwoRuns rank (A \ B) := by
  let l := A.filter (fun x => ∀ b ∈ B, rank x < rank b)
  let r := A.filter (fun x => ∀ b ∈ B, rank b < rank x)
  refine ⟨l,r,?_,?_,?_⟩
  · intro x hx y hy z hxz hzy
    obtain ⟨hx',_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy',h⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨ha _ hx' _ hy' _ hxz hzy,fun b h' => lt_of_le_of_lt hzy (h b h')⟩
  · intro x hx y hy z hxz hzy
    obtain ⟨hx',h⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy',_⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨ha _ hx' _ hy' _ hxz hzy,fun b h' => lt_of_lt_of_le (h b h') hxz⟩
  · ext x
    simp only [l,r,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨hx,hn⟩
      by_cases h : ∀ b ∈ B, rank x < rank b
      · exact Or.inl ⟨hx,h⟩
      have hex : ∃ a ∈ B, rank a ≤ rank x := by
        by_contra hn'
        exact h (fun a ha' => Nat.lt_of_not_ge (fun hle => hn' ⟨a,ha',hle⟩))
      obtain ⟨a,ha',hle⟩ := hex
      exact Or.inr ⟨hx,fun b hb' => Nat.lt_of_not_ge (fun h' => hn (hb a ha' b hb' x hle h'))⟩
    · rintro (⟨hx,h⟩ | ⟨hx,h⟩)
      · exact ⟨hx,fun h' => lt_irrefl _ (h x h')⟩
      · exact ⟨hx,fun h' => lt_irrefl _ (h x h')⟩


open Hereditary

/-- A linear order for a laminar family. Pulling a maximal member to the
front is stable on every other member, which lies inside or outside it. -/
lemma order_laminar {n : ℕ} (H : Family n) (hl : Laminar H) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ ∀ X ∈ H, Interval r X := by
  induction h : H.card using Nat.strong_induction_on generalizing H with
  | h k ih =>
    by_cases hn : H.Nonempty
    · obtain ⟨A,ha,hmax⟩ := Finset.exists_max_image H Finset.card hn
      have hlt : (H.erase A).card < k := h ▸ Finset.card_erase_lt_of_mem ha
      obtain ⟨f,hf,ho⟩ := ih _ hlt _ (hl.mono (Finset.erase_subset A H)) rfl
      let N := Finset.univ.sup f + 1
      have bound : ∀ x, f x < N := fun x => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x))
      let r := fun x => if x ∈ A then f x else N + f x
      have hfront : Interval r A := by
        intro x _ y hy z _ hzy
        by_contra hz
        simp only [r,hy,hz,↓reduceIte] at hzy
        have := bound y
        omega
      refine ⟨r,?_,?_⟩
      · intro x y heq
        have hx := bound x
        have hy := bound y
        apply hf
        unfold r at heq
        split_ifs at heq <;> omega
      · intro X hx
        by_cases he : X = A
        · rw [he]; exact hfront
        have hi := ho X (Finset.mem_erase.mpr ⟨he,hx⟩)
        intro x hxx y hyy z hxz hzy
        rcases (not_crosses_iff _ _).mp (hl X hx A ha) with hs | hs | hd
        · have hz := hfront x (hs hxx) y (hs hyy) z hxz hzy
          apply hi x hxx y hyy z
          · simpa only [r, hs hxx, hz, ↓reduceIte] using hxz
          · simpa only [r, hs hyy, hz, ↓reduceIte] using hzy
        · exact (he (Finset.eq_of_subset_of_card_le hs (hmax X hx)).symm).elim
        · have nx := Finset.disjoint_left.mp hd hxx
          have ny := Finset.disjoint_left.mp hd hyy
          have nz : z ∉ A := by
            intro hz
            simp only [r,nx,hz,↓reduceIte] at hxz
            have := bound z
            omega
          simp only [r,nx,nz,↓reduceIte] at hxz
          simp only [r,ny,nz,↓reduceIte] at hzy
          exact hi x hxx y hyy z (by omega) (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨Fin.val, fun _ _ he => Fin.ext he, by simp⟩

theorem two_runs {n : ℕ} (P : Family n) (h : Phi P ∅) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ ∀ S ∈ P, TwoRuns r S := by
  obtain ⟨B,hd,hl⟩ := h
  obtain ⟨r,hr,hc⟩ := order_laminar _ hl
  refine ⟨r,hr,?_⟩
  intro S hs
  have a := hc (S ∪ B S) (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨S,hs,rfl⟩)))
  have b := hc (B S) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S,hs,rfl⟩))
  have h' := difference a b
  rw [Finset.union_sdiff_cancel_right (hd S hs).symm] at h'
  exact h'

/-- The input order only promises two runs. This writes the exact
single-prefix selection condition in terms of the original row labels. -/
def Encodes {d : ℕ} (labels : List (Rows d)) (es : List Mark) (g : ℕ) : Prop :=
  Ordered 0 labels.length es (fun _ => 0) ∧ Sparse 0 labels.length es ∧
    ∀ i ≤ labels.length, misses es g i =
      (Finset.univ \ ((labels.take i).toFinset.biUnion id)).card

theorem label_prefix {d : ℕ} (labels : List (Rows d)) (es : List Mark) (g : ℕ)
    (h : Encodes labels es g) :
    let uncovered := fun i => (Finset.univ \ ((labels.take i).toFinset.biUnion id)).card
    let r := firstPrefix labels.length es g
    r.2 ≤ 1 + 31 * labels.length ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ labels.length → 1 < uncovered i
    | some j => j < labels.length ∧ uncovered (j+1) ≤ 1 ∧
        ∀ i, 0 < i → i ≤ j → 1 < uncovered i) := by
  obtain ⟨ho,hs,he⟩ := h
  obtain ⟨hc,hp⟩ := prefix_result _ _ g ho hs
  refine ⟨hc,?_⟩
  cases er : (firstPrefix labels.length es g).1 with
  | none =>
    rw [er] at hp
    intro i hi hle
    dsimp only
    rw [← he i hle]
    exact hp i hi hle
  | some j =>
    rw [er] at hp
    obtain ⟨_,hlt,hj,hfirst⟩ := (show First es g 0 labels.length j from hp)
    refine ⟨hlt,?_,?_⟩
    · dsimp only
      rw [← he _ hlt]
      exact hj
    · intro i hi hle
      dsimp only
      rw [← he i (by omega)]
      exact hfirst i hi hle

end PersistentPhylogeny.Intervals
