module

public import PersistentPhylogeny.RankTable
public import PersistentPhylogeny.DiscoveryPrefix

@[expose] public section

/-! A row rank is assigned either a child number at the current node
or no number outside that node. Record only the first rank of each
child. A child need not be an interval in the original row order. -/
namespace PersistentPhylogeny.ChildRanks

open SparseGraph RankTable Hereditary

abbrev Owners (n : ℕ) := ℕ → Option (Fin n)

structure State (n : ℕ) where
  seen : Fin n → Bool
  marked : Marks
  work : ℕ

variable {n : ℕ}

def advance (u : State n) (k : ℕ) : Option (Fin n) → State n
  | none => ⟨u.seen,u.marked,u.work+4⟩
  | some i =>
    let fresh := !(u.seen i)
    ⟨fun j => if j = i then true else u.seen j,
      fun x => if x = k then fresh else u.marked x,u.work+12⟩

def sweep (f : Owners n) : ℕ → State n
  | 0 => ⟨fun _ => false,fun _ => false,2+4*n⟩
  | k+1 => advance (sweep f k) k (f k)

def First (f : Owners n) (x : ℕ) :=
  ∃ i, f x = some i ∧ ∀ y < x, f y ≠ some i

lemma sweep_spec (f : Owners n) (k : ℕ) :
    (sweep f k).work ≤ 2+4*n+12*k ∧
    (∀ i, (sweep f k).seen i = true ↔ ∃ x < k, f x = some i) ∧
    ∀ x, (sweep f k).marked x = true ↔ x < k ∧ First f x := by
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    obtain ⟨hw,hs,hm⟩ := ih
    have occur : ∀ i, (∃ x < k+1, f x = some i) ↔ f k = some i ∨ ∃ x < k, f x = some i := by
      intro i
      constructor
      · rintro ⟨x,hx,h⟩
        by_cases he : x = k
        · exact Or.inl (he ▸ h)
        · exact Or.inr ⟨x,by omega,h⟩
      · rintro (h | ⟨x,hx,h⟩)
        · exact ⟨k,by omega,h⟩
        · exact ⟨x,by omega,h⟩
    rw [sweep]
    cases e : f k with
    | none =>
      refine ⟨show (sweep f k).work+4 ≤ _ by omega,?_,?_⟩
      · intro i
        simpa only [advance,occur,e,reduceCtorEq,false_or] using hs i
      · intro x
        change (sweep f k).marked x = true ↔ _
        rw [hm]
        by_cases h : x = k
        · subst x
          simp [First,e]
        · rw [show x < k+1 ↔ x < k by omega]
    | some i =>
      refine ⟨show (sweep f k).work+12 ≤ _ by omega,?_,?_⟩
      · intro j
        rw [occur]
        by_cases h : j = i
        · subst j
          simp [advance,e]
        · simp [advance,e,h,Ne.symm h,hs]
      · intro x
        change (if x = k then !(sweep f k).seen i else (sweep f k).marked x) = true ↔ _
        by_cases h : x = k
        · subst x
          have hn : (!(sweep f k).seen i) = true ↔ ¬ (sweep f k).seen i = true := by
            cases (sweep f k).seen i <;> decide
          simp only [↓reduceIte,hn,hs]
          simp [First,e]
        · simp only [h,↓reduceIte,hm,show x < k+1 ↔ x < k by omega]

lemma representative (f : Owners n) (i : Fin n) (k : ℕ) (h : ∃ x < k, f x = some i) :
    ∃ x < k, f x = some i ∧ First f x := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    by_cases g : ∃ x < k, f x = some i
    · obtain ⟨x,hx,he,hf⟩ := ih g
      exact ⟨x,by omega,he,hf⟩
    · obtain ⟨x,hx,he⟩ := h
      have e : x = k := by
        by_contra hn
        exact g ⟨x,by omega,he⟩
      subst x
      exact ⟨k,hx,he,i,he,fun y hy hh => g ⟨y,hy,hh⟩⟩

def cell (f : Owners n) (i : Fin n) : Rows n :=
  Finset.univ.filter fun x => f x.val = some i

def supportOf (n : ℕ) (a : Label) : Rows n :=
  Finset.univ.filter fun x =>
    (a.left.lo ≤ x.val ∧ x.val ≤ a.left.hi) ∨ (a.right.lo ≤ x.val ∧ x.val ≤ a.right.hi)

lemma member (x : Fin n) (a : Label) : x ∈ supportOf n a ↔ a.has x.val :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

lemma owner (f : Owners n) (x i : Fin n) : x ∈ cell f i ↔ f x.val = some i := by
  simp [cell]

def Multiple (f : Owners n) (a : Label) :=
  ∃ i j : Fin n, i ≠ j ∧ ∃ x y : Fin n, f x.val = some i ∧ f y.val = some j ∧
    a.has x.val ∧ a.has y.val

/-- If a column meets two children, compatibility with each child
forces it to be constant throughout that child. -/
lemma whole (f : Owners n) (a : Label) (h : Multiple f a)
    (hc : ∀ i, ¬ Crosses (cell f i) (supportOf n a))
    (i : Fin n) (x y : Fin n) (hx : f x.val = some i) (hy : f y.val = some i)
    (ha : a.has x.val) : a.has y.val := by
  obtain ⟨u,v,hn,r,s,hr,hs,ar,as'⟩ := h
  by_contra hny
  apply hc i
  refine ⟨⟨x,Finset.mem_inter.mpr ⟨(owner f x i).mpr hx,(member x a).mpr ha⟩⟩,
    ⟨y,Finset.mem_sdiff.mpr ⟨(owner f y i).mpr hy,mt (member y a).mp hny⟩⟩,?_⟩
  by_cases e : u = i
  · subst u
    exact ⟨s,Finset.mem_sdiff.mpr ⟨(member s a).mpr as',fun h' =>
      hn (Option.some.inj (((owner f s i).mp h').symm.trans hs))⟩⟩
  · exact ⟨r,Finset.mem_sdiff.mpr ⟨(member r a).mpr ar,fun h' =>
      e (Option.some.inj (hr.symm.trans ((owner f r i).mp h')))⟩⟩

def projectChildren (f : Owners n) (A : List Label) : List Label × ℕ × ℕ :=
  let u := sweep f n
  let p := make u.marked n
  let b := convert p.1 A
  (b.1,p.1 n,u.work+p.2+b.2+6)

theorem child_labels (f : Owners n) (A : List Label) (ha : Bounded n A) :
    let R := (sweep f n).marked
    let b := projectChildren f A
    b.2.2 ≤ 12+25*n+26*A.length ∧ b.1.length ≤ A.length ∧
    b.2.1 = before R n ∧ b.2.1 ≤ n ∧ Bounded b.2.1 b.1 ∧
    (∀ x, R x = true ↔ x < n ∧ First f x) ∧
    ∀ i : Fin n, (∃ x < n, f x = some i) →
      ∃ x < n, f x = some i ∧ R x = true ∧
        ∀ a ∈ A, Multiple f a → (∀ j, ¬ Crosses (cell f j) (supportOf n a)) →
          ∀ y : Fin n, f y.val = some i →
            ((∃ z ∈ b.1, mapped (make R n).1 a = some z ∧ z.id = a.id ∧ z.has (before R x)) ↔
              a.has y.val) := by
  let R := (sweep f n).marked
  obtain ⟨hw,_,hf⟩ := sweep_spec f n
  obtain ⟨hc,hl,hb,_,_,hp⟩ := rank_projection R n A ha
  have e : (projectChildren f A).2.1 = before R n := (make_spec R n).2 n le_rfl
  refine ⟨?_,hl,e,e.trans_le (cap R n),?_,hf,?_⟩
  · change (sweep f n).work+(make R n).2+(convert (make R n).1 A).2+6 ≤ _
    change (make R n).2+(convert (make R n).1 A).2+2 ≤ _ at hc
    omega
  · rw [e]
    exact hb
  · intro i hi
    obtain ⟨x,hx,he,hfirst⟩ := representative f i n hi
    have hr : R x = true := (hf x).mpr ⟨hx,hfirst⟩
    refine ⟨x,hx,he,hr,?_⟩
    intro a h hm hq y hy
    exact (hp a h x hr).trans
      ⟨whole f a hm hq i ⟨x,hx⟩ y he hy,whole f a hm hq i y ⟨x,hx⟩ hy he⟩

end PersistentPhylogeny.ChildRanks
