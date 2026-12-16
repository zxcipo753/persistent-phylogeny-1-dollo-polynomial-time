module

public import PersistentPhylogeny.Refine
public import PersistentPhylogeny.RankScan

@[expose] public section

/-! The same discovery interpreter accepts both encodings. The dense
fallback uses a star of two-point labels per column. For a supplied
order, one label per nonempty column suffices. -/
namespace PersistentPhylogeny.Run

open Hereditary SparseGraph Intervals
open scoped Classical

variable {n m : ℕ}

structure Layout (n : ℕ) where
  order : Fin n ≃ Fin n
  sparse : Bool

def Layout.rank (u : Layout n) (x : Fin n) := (u.order x).val

def FitsInput (u : Layout n) (M : Bank n m) (F : Rows m) :=
  u.sparse = true → ∀ i ∈ F, TwoRuns u.rank (support M i)

def point (x : ℕ) : Span := ⟨x,x,le_rfl⟩

def holes (u : Layout n) (S : Rows n) :=
  let p := bounds u.rank (fun x => decide (x ∈ S))
  Finset.univ.filter fun x => p.hit (u.rank x) = true ∧ x ∉ S

lemma holes_eq (u : Layout n) (S : Rows n) : holes u S = hull u.rank S \ S := by
  have e := (bounds_spec u.rank (fun x => decide (x ∈ S)) S
    (fun _ => decide_eq_true_iff)).1
  ext x
  simp only [holes,Finset.mem_filter,Finset.mem_univ,true_and,e,Finset.mem_sdiff]

def endpoints (u : Layout n) (S : Rows n) (id : ℕ) (h : S.Nonempty) : Label :=
  let a := (S.image u.rank).min' (h.image _)
  let b := (S.image u.rank).max' (h.image _)
  let g := (holes u S).image u.rank
  if hg : g.Nonempty then
    ⟨id,⟨a,max a (g.min' hg-1),le_max_left _ _⟩,⟨min b (g.max' hg+1),b,min_le_left _ _⟩⟩
  else ⟨id,⟨a,max a b,le_max_left _ _⟩,⟨a,max a b,le_max_left _ _⟩⟩

lemma extremes (u : Layout n) (S : Rows n) (h : S.Nonempty) (x : Fin n) :
    x ∈ hull u.rank S ↔
      (S.image u.rank).min' (h.image _) ≤ u.rank x ∧
      u.rank x ≤ (S.image u.rank).max' (h.image _) := by
  rw [in_hull]
  constructor
  · rintro ⟨⟨l,hl,he⟩,r,hr,hf⟩
    exact ⟨(Finset.min'_le _ _ (Finset.mem_image_of_mem _ hl)).trans he,
      hf.trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hr))⟩
  · rintro ⟨a,b⟩
    obtain ⟨l,hl,el⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image u.rank))
    obtain ⟨r,hr,er⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image u.rank))
    exact ⟨⟨l,hl,el.trans_le a⟩,r,hr,b.trans_eq er.symm⟩

lemma endpoint_eq (u : Layout n) (S : Rows n) (id : ℕ) (h : S.Nonempty)
    (ht : TwoRuns u.rank S) :
    let z := endpoints u S id h
    z.id = id ∧ z.left.hi < n ∧ z.right.hi < n ∧
      ∀ x, z.has (u.rank x) ↔ x ∈ S := by
  let a := (S.image u.rank).min' (h.image _)
  let b := (S.image u.rank).max' (h.image _)
  obtain ⟨l,hl,el⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image u.rank))
  obtain ⟨r,hr,er⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image u.rank))
  change u.rank l = a at el
  change u.rank r = b at er
  have bn : b < n := er ▸ (show u.rank r < n from (u.order r).isLt)
  have le : a ≤ b := (Finset.min'_le _ _ (Finset.mem_image_of_mem u.rank hr)).trans_eq er
  have mark : ∀ x, x ∈ S ↔ (a ≤ u.rank x ∧ u.rank x ≤ b) ∧ x ∉ holes u S := by
    intro x
    rw [holes_eq,← extremes u S h x,Finset.mem_sdiff]
    exact ⟨fun hx => ⟨hull_sub _ _ hx,fun y => y.2 hx⟩,
      fun hx => Classical.byContradiction fun g => hx.2 ⟨hx.1,g⟩⟩
  unfold endpoints
  dsimp only
  split
  next hg =>
    let g := holes u S
    let c := (g.image u.rank).min' hg
    let d := (g.image u.rank).max' hg
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp (Finset.min'_mem _ hg)
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hg)
    change u.rank p = c at ep
    change u.rank q = d at eq
    have hole : Interval u.rank g := by
      unfold g
      rw [holes_eq]
      exact (holes_iff _ _).mpr ht
    have range : ∀ x, x ∈ g ↔ c ≤ u.rank x ∧ u.rank x ≤ d := by
      intro x
      rw [← extremes u g ⟨p,hp⟩ x]
      exact ⟨fun h' => hull_sub _ _ h',fun h' => (hull_le_iff _ _).mpr hole h'⟩
    have cd : c ≤ d := ((range q).mp hq).1.trans_eq eq
    have ac : a < c := by
      have hn := ((mark l).mp hl).2
      have hv := (range l).not.mp hn
      have hl' : a ≤ c := ((extremes u S h p).mp (Finset.mem_sdiff.mp
        (show p ∈ hull u.rank S \ S by rw [← holes_eq]; exact hp)).1).1.trans_eq ep
      omega
    have db : d < b := by
      have hn := ((mark r).mp hr).2
      have hv := (range r).not.mp hn
      have hr' : d ≤ b := eq.symm.trans_le ((extremes u S h q).mp (Finset.mem_sdiff.mp
        (show q ∈ hull u.rank S \ S by rw [← holes_eq]; exact hq)).1).2
      omega
    change id = id ∧ max a (c-1) < n ∧ b < n ∧ ∀ x,
      (a ≤ u.rank x ∧ u.rank x ≤ max a (c-1) ∨ min b (d+1) ≤ u.rank x ∧ u.rank x ≤ b) ↔ _
    refine ⟨rfl,by omega,bn,?_⟩
    intro x
    rw [mark x]
    have hx : x ∈ holes u S ↔ c ≤ u.rank x ∧ u.rank x ≤ d := range x
    rw [hx]
    omega
  next hg =>
    change id = id ∧ max a b < n ∧ max a b < n ∧ ∀ x,
      (a ≤ u.rank x ∧ u.rank x ≤ max a b ∨ a ≤ u.rank x ∧ u.rank x ≤ max a b) ↔ _
    refine ⟨rfl,by omega,by omega,?_⟩
    intro x
    have hx : x ∉ holes u S := fun e => hg ((show (holes u S).Nonempty from ⟨x,e⟩).image u.rank)
    have hab : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem _ _)
    rw [mark x]
    simp only [hx, not_false_eq_true, and_true, max_eq_right hab, or_self]

def labels (u : Layout n) (S : Rows n) (id : ℕ) : List Label :=
  if h : S.Nonempty then
    if u.sparse then [endpoints u S id h]
    else (ids S).map fun x => ⟨id,point (u.rank (S.min' h)),point (u.rank x)⟩
  else []

def table (u : Layout n) (M : Bank n m) (F : Rows m) :=
  (ids F).flatMap fun i => labels u (support M i) i.val

def payload (M : Bank n m) (z : Label) :=
  if h : z.id < m then support M ⟨z.id,h⟩ else ∅

lemma point_has (x y : ℕ) : (point x).has y ↔ y = x := by
  simp only [Span.has,point]
  omega

lemma labels_spec (u : Layout n) (S : Rows n) (id : ℕ) (hs : S.Nonempty)
    (ht : u.sparse = true → TwoRuns u.rank S) :
    let A := labels u S id
    Bounded n A ∧ A.length ≤ (if u.sparse then 1 else n) ∧
    (∀ z ∈ A, z.id = id ∧ ∀ x, z.has (u.rank x) → x ∈ S) ∧
    ∀ x ∈ S, ∃ z ∈ A, z.has (u.rank (S.min' hs)) ∧ z.has (u.rank x) := by
  have hm := Finset.min'_mem S hs
  simp only [labels,hs,↓reduceDIte]
  split
  next h =>
    obtain ⟨he,h₁,h₂,hx⟩ := endpoint_eq u S id hs (ht h)
    simp only [List.mem_singleton,List.length_cons,List.length_nil]
    refine ⟨?_,le_rfl,?_,?_⟩
    · intro z hz
      have e : z = endpoints u S id hs := by simpa using hz
      subst z
      exact ⟨h₁,h₂⟩
    · rintro z rfl
      exact ⟨he,fun x => (hx x).mp⟩
    · exact fun x hc => ⟨_,rfl,(hx _).mpr hm,(hx _).mpr hc⟩
  next h =>
    have inj : Function.Injective u.rank := fun _ _ e => u.order.injective (Fin.ext e)
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨(u.order _).isLt,(u.order x).isLt⟩
    · rw [List.length_map,ids_length]
      simpa [h] using Direct.row_limit S
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      refine ⟨rfl,?_⟩
      intro y hy
      simp only [Label.has,point_has] at hy
      rcases hy with he | he
      · exact (inj he).symm ▸ hm
      · exact (inj he).symm ▸ (ids_mem _ _).mp hx
    · intro x hx
      exact ⟨_,List.mem_map.mpr ⟨x,(ids_mem _ _).mpr hx,rfl⟩,
        Or.inl ((point_has _ _).mpr rfl),Or.inr ((point_has _ _).mpr rfl)⟩

theorem input_labels (u : Layout n) (M : Bank n m) (F : Rows m) (ht : FitsInput u M F)
    (hp : ∀ i ∈ F, (support M i).Nonempty) :
    let A := table u M F
    Bounded n A ∧ A.length ≤ m*(if u.sparse then 1 else n) ∧
    (∀ z ∈ A, (∃ i ∈ F, payload M z = support M i) ∧
      ∀ x, z.has (u.rank x) → x ∈ payload M z) ∧
    ∀ i ∈ F, ∀ x ∈ support M i, ∀ y ∈ support M i, Path (SameLabel A) (u.rank x) (u.rank y) := by
  have aux := fun i hi => labels_spec u (support M i) i.val (hp i hi) (fun h => ht h i hi)
  have mem : ∀ z, z ∈ table u M F ↔ ∃ i ∈ F, z ∈ labels u (support M i) i.val := by
    intro z
    simp only [table,List.mem_flatMap,ids_mem]
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,h,hz'⟩ := (mem z).mp hz
    exact (aux i h).1 z hz'
  · have le : ∀ xs : List (Fin m), (∀ i ∈ xs, i ∈ F) →
        (xs.flatMap (fun i => labels u (support M i) i.val)).length ≤
          xs.length*(if u.sparse then 1 else n) := by
      intro xs
      induction xs with
      | nil => simp
      | cons i xs ih =>
        intro h
        have ha := (aux i (h i List.mem_cons_self)).2.1
        have hb := ih (fun j hj => h _ (List.mem_cons_of_mem _ hj))
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
        omega
    have hv := le (ids F) (fun i => (ids_mem _ _).mp)
    rw [ids_length] at hv
    exact hv.trans (Nat.mul_le_mul_right _ (Direct.row_limit F))
  · intro z hz
    obtain ⟨i,h,hz'⟩ := (mem z).mp hz
    obtain ⟨he,hx⟩ := (aux i h).2.2.1 z hz'
    have eq : payload M z = support M i := by simp [payload,he]
    rw [eq]
    exact ⟨⟨i,h,rfl⟩,hx⟩
  · intro i h x hx y hy
    obtain ⟨a,ha,hm,hax⟩ := (aux i h).2.2.2 x hx
    obtain ⟨b,hb,hn,hby⟩ := (aux i h).2.2.2 y hy
    exact .trans (.step ⟨a,(mem a).mpr ⟨i,h,ha⟩,hax,hm⟩)
      (.step ⟨b,(mem b).mpr ⟨i,h,hb⟩,hn,hby⟩)

end PersistentPhylogeny.Run
