module

public import PersistentPhylogeny.RunOrder

@[expose] public section

/-! Refinement of the first-cover instruction for arbitrary targets,
including the possibly disconnected target of the second search.
Prepend singleton labels on the complement. Reserve one never-covered
position at the end, so "at most one gap" means "target covered". -/
namespace PersistentPhylogeny.Run

open Hereditary SparseGraph EndpointBank
open scoped Classical

variable {n m : ℕ} {u : Layout n} {M : Bank n m} {l : List Label}

def pad (u : Layout n) (U : Rows n) :=
  (ids (Finset.univ \ U)).map fun x => (⟨0,point (u.rank x),point (u.rank x)⟩ : Label)

def Exact (u : Layout n) (M : Bank n m) (l : List Label) :=
  Bounded n l ∧ ∀ a ∈ l, ∀ x, a.has (u.rank x) ↔ x ∈ payload M a

lemma exact_sparse (u : Layout n) (M : Bank n m) (F : Rows m)
    (hu : u.sparse = true) (fit : FitsInput u M F)
    (pos : ∀ i ∈ F, (support M i).Nonempty) :
    Exact u M (table u M F) := by
  refine ⟨(input_labels u M F fit pos).1,?_⟩
  intro a ha x
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ha
  have hf := (ids_mem _ _).mp hi
  simp only [labels, pos i hf, ↓reduceDIte] at h
  have he : a = endpoints u (support M i) i.val (pos i hf) := by simpa [hu] using h
  subst a
  obtain ⟨eid,_,_,hx⟩ := endpoint_eq u _ i.val (pos i hf) (fit hu i hf)
  simpa [payload,eid] using (show
    (endpoints u (support M i) i.val (pos i hf)).has (u.rank x) ↔ x ∈ support M i from hx x)

lemma pad_bounded (u : Layout n) (U : Rows n) :
    Bounded n (pad u U) ∧ (pad u U).length ≤ n := by
  constructor
  · intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨(u.order x).isLt,(u.order x).isLt⟩
  · rw [pad,List.length_map,ids_length]
    exact Direct.row_limit _

lemma pad_iff (u : Layout n) (U : Rows n) (x : Fin n) :
    (∃ a ∈ pad u U, a.has (u.rank x)) ↔ x ∉ U := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    simp only [Label.has,point_has,or_self] at h
    have e : x = y := u.order.injective (Fin.ext h)
    rw [e]
    exact (Finset.mem_sdiff.mp ((ids_mem _ _).mp hy)).2
  · intro h
    exact ⟨_,List.mem_map.mpr ⟨x,(ids_mem _ _).mpr
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩),rfl⟩,Or.inl ((point_has _ _).mpr rfl)⟩

lemma gap_guard (l : List Label) (i x d : ℕ)
    (h : ∀ a ∈ l.take i, ¬ a.has (x+d)) :
    1 ≤ gaps l i x (d+1) ∧
    (gaps l i x (d+1) ≤ 1 ↔ ∀ y, x ≤ y → y < x+d → ∃ a ∈ l.take i, a.has y) := by
  have bit : ∀ y, (l.take i).any (fun a => decide (a.left.lo ≤ y ∧ y ≤ a.left.hi ∨
      a.right.lo ≤ y ∧ y ≤ a.right.hi)) = true ↔ ∃ a ∈ l.take i, a.has y := by
    intro y
    simp only [List.any_eq_true,decide_eq_true_eq,Label.has,Span.has]
  induction d generalizing x with
  | zero =>
    have he : ¬ ∃ a ∈ l.take i, a.has x := fun ⟨a,ha,hy⟩ => h _ ha hy
    rw [gaps]
    simp only [bit,he,↓reduceIte,gaps]
    exact ⟨le_rfl,iff_of_true le_rfl (fun _ _ _ => by omega)⟩
  | succ d ih =>
    have e : x+1+d = x+(d+1) := by omega
    obtain ⟨lo,hr⟩ := ih (x+1) (by rw [e]; exact h)
    rw [gaps]
    simp only [bit]
    split
    next hx =>
      refine ⟨by omega,?_⟩
      rw [Nat.zero_add,hr]
      constructor
      · intro f y hy hy'
        by_cases eq : y = x
        · exact eq.symm ▸ hx
        · exact f y (by omega) (by omega)
      · exact fun f y hy hy' => f y (by omega) (by omega)
    next hx =>
      exact ⟨by omega,iff_of_false (by omega) (fun f => hx (f _ le_rfl (by omega)))⟩

lemma take_head {α : Type} (xs ys : List α) (i : ℕ) :
    (xs++ys).take (xs.length+i) = xs++ys.take i := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [List.cons_append,List.length_cons,Nat.succ_add,
      List.take_succ_cons,ih,List.cons_append]

lemma in_take {α : Type} {x : α} {xs : List α} {k : ℕ} (h : x ∈ xs.take k) :
    x ∈ xs := by
  induction xs generalizing k with
  | nil => simp at h
  | cons y ys ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      rcases List.mem_cons.mp (show x ∈ y::ys.take k from h) with rfl | a
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih a)

lemma padded_cover (h : Exact u M l) (U : Rows n) (i : ℕ) :
    gaps (pad u U ++ l) ((pad u U).length+i) 0 (n+1) ≤ 1 ↔
      U ⊆ cover ((l.take i).map (payload M)) := by
  let a := pad u U
  have hb : Bounded n (a ++ l) := by
    intro z hz
    exact (List.mem_append.mp hz).elim ((pad_bounded u U).1 z) (h.1 z)
  have endpt : ∀ z ∈ (a++l).take (a.length+i), ¬ z.has (0+n) := by
    intro z hz hy
    have hl := hit_rank hb (in_take hz) hy
    omega
  rw [(gap_guard _ _ _ _ endpt).2,take_head,Nat.zero_add]
  constructor
  · intro g x hx
    obtain ⟨z,hz,hy⟩ := g (u.rank x) (Nat.zero_le _) (u.order x).isLt
    rcases List.mem_append.mp hz with hz | hz
    · exact ((pad_iff u U x).mp ⟨z,hz,hy⟩ hx).elim
    · exact in_cover.mpr ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,
        (h.2 z (in_take hz) x).mp hy⟩
  · intro g y _ hy
    obtain ⟨x,rfl⟩ := rank_on u hy
    by_cases hx : x ∈ U
    · obtain ⟨d,hd,hx'⟩ := in_cover.mp (g hx)
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hd
      exact ⟨z,List.mem_append_right _ hz,(h.2 z (in_take hz) x).mpr hx'⟩
    · obtain ⟨z,hz,he⟩ := (pad_iff u U x).mpr hx
      exact ⟨z,List.mem_append_left _ hz,he⟩

lemma take_mono {α : Type} (xs : List α) {i j : ℕ} (h : i ≤ j) :
    ∀ a ∈ xs.take i, a ∈ xs.take j := by
  induction xs generalizing i j with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        intro a ha
        exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right
          (ih (Nat.le_of_succ_le_succ h) a))

lemma small_after (xs : List Label) (d i j : ℕ) (h : i ≤ j) :
    gaps xs j 0 d ≤ gaps xs i 0 d := by
  have aux : ∀ k x, gaps xs j x k ≤ gaps xs i x k := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro x
      rw [gaps,gaps]
      apply Nat.add_le_add _ (ih (x+1))
      split
      · exact Nat.zero_le _
      next hn =>
        split
        next he =>
          obtain ⟨z,hz,hg⟩ := List.any_eq_true.mp he
          exact (hn (List.any_eq_true.mpr ⟨z,take_mono xs h _ hz,hg⟩)).elim
        next => exact le_rfl
  exact aux _ _

lemma take_map {α β : Type} (f : α → β) (xs : List α) (i : ℕ) :
    (xs.take i).map f = (xs.map f).take i := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih => cases i <;> simp [ih]

/-- For each successful dense cut, the endpoint algorithm returns the
same split position in the original label sequence. -/
theorem interval_cut (u : Layout n) (M : Bank n m) (l : List Label) (h : Exact u M l)
    (U : Rows n) (pos : U.Nonempty) (hc : U ⊆ cover (l.map (payload M))) :
    let d := pad u U
    let result := EndpointBank.find (n+1) (d++l)
    result.2 ≤ 84+1176*n+1136*l.length ∧
    ∃ p T q, l.map (payload M) = p++T::q ∧
      result.1 = some (d.length+p.length) ∧ cut U ∅ (l.map (payload M)) = (cover p,T) := by
  let d := pad u U
  let a := d++l
  obtain ⟨p,T,q,eq,ec,hn,hy⟩ := cut_spec U _ pos hc
  have le : d.length+p.length+1 ≤ a.length := by
    have he := congrArg List.length eq
    rw [List.length_map,List.length_append,List.length_cons] at he
    rw [show a.length = d.length+l.length from List.length_append]
    omega
  have lo : 1 < gaps a (d.length+p.length) 0 (n+1) := by
    apply Nat.lt_of_not_ge
    change ¬ gaps a (d.length+p.length) 0 (n+1) ≤ 1
    have et : (p++T::q).take p.length = p := by simp
    rw [padded_cover h U,take_map,eq,et]
    exact hn
  have hi : gaps a (d.length+p.length+1) 0 (n+1) ≤ 1 := by
    rw [Nat.add_assoc,padded_cover h U,take_map,eq,take_head,List.take_succ_cons,
      List.take_zero,cover_add]
    exact hy
  obtain ⟨hw,hs⟩ := endpoint_prefix (n+1) a
  have bound : d.length ≤ n := (pad_bounded u U).2
  refine ⟨hw.trans ?_,p,T,q,eq,?_,ec⟩
  · rw [show a.length = d.length+l.length from List.length_append]
    omega
  · change (EndpointBank.find (n+1) a).1 = _
    cases e : (EndpointBank.find (n+1) a).1 with
    | none =>
      rw [e] at hs
      exact (Nat.not_lt_of_ge hi (hs _ (by omega) le)).elim
    | some j =>
      rw [e] at hs
      have lower : d.length+p.length ≤ j := by
        by_contra hn'
        have := (small_after a (n+1) (j+1) (d.length+p.length) (by omega)).trans hs.2.1
        omega
      have upper : j ≤ d.length+p.length := by
        by_contra hn'
        exact Nat.not_lt_of_ge hi (hs.2.2 _ (by omega) (by omega))
      exact congrArg some (Nat.le_antisymm upper lower)

end PersistentPhylogeny.Run
