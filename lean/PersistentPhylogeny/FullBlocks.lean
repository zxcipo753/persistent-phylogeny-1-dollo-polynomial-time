module

public import PersistentPhylogeny.Expanded

@[expose] public section

namespace PersistentPhylogeny.Expanded

open scoped Classical
variable {g : Full} {t : ℕ} {A B : Mask}

lemma pair_ok {i j w : ℕ} (hi : i < w) (hj : j < w)
    (z : ℕ) (hz : z < w) (hx : z ≠ i) (hy : z ≠ j) : Proper w (pair i j) := by
  refine ⟨?_,⟨z,hz,not_or.mpr ⟨hx,hy⟩⟩,i,Or.inl rfl⟩
  rintro x (rfl | rfl)
  · exact hi
  · exact hj

lemma prefix_ok {i w : ℕ} (hi : i < w) (h : 0 < i) : Proper w (below i) :=
  ⟨fun _ hx => Nat.lt_trans hx hi,⟨i,hi,Nat.lt_irrefl _⟩,0,h⟩

lemma more {u : ℕ} (h : Proper t A) (hu : t < u) : Proper u A :=
  ⟨fun _ hx => (h.1 _ hx).trans hu,⟨t,hu,fun hx => Nat.lt_irrefl _ (h.1 _ hx)⟩,h.2.2⟩

lemma base_block (r : Bool) : Block (layers r 0) := by
  cases r
  · change (∀ A ∈ [pair 0 1,pair 0 2,pair 1 3,pair 2 3], Proper 4 A) ∧ _
    refine ⟨?_,?_,by decide⟩
    · intro A ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact pair_ok (by decide) (by decide) 2 (by decide) (by decide) (by decide)
      · exact pair_ok (by decide) (by decide) 1 (by decide) (by decide) (by decide)
      · exact pair_ok (by decide) (by decide) 0 (by decide) (by decide) (by decide)
      · exact pair_ok (by decide) (by decide) 0 (by decide) (by decide) (by decide)
    · intro p h a i hi
      have h₁ := h (pair 0 1) (by simp [Full.all,layers,bank,base]) 0 (Or.inl rfl) 1 (Or.inr rfl) a
      have h₂ := h (pair 0 2) (by simp [Full.all,layers,bank,base]) 0 (Or.inl rfl) 2 (Or.inr rfl) a
      have h₃ := h (pair 1 3) (by simp [Full.all,layers,bank,base]) 1 (Or.inl rfl) 3 (Or.inr rfl) h₁
      change i < 4 at hi
      have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases options with rfl | rfl | rfl | rfl <;> assumption
  · change (∀ A ∈ [pair 0 1,pair 0 3,pair 2 3,below 3], Proper 4 A) ∧ _
    refine ⟨?_,?_,by decide⟩
    · intro A ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact pair_ok (by decide) (by decide) 2 (by decide) (by decide) (by decide)
      · exact pair_ok (by decide) (by decide) 1 (by decide) (by decide) (by decide)
      · exact pair_ok (by decide) (by decide) 0 (by decide) (by decide) (by decide)
      · exact prefix_ok (by decide) (by decide)
    · intro p h a i hi
      change i < 4 at hi
      by_cases hi' : i < 3
      · exact h (below 3) (by simp [Full.all,layers,reds]) 0 (by exact Nat.zero_lt_succ 2) i hi' a
      · have e : i = 3 := by omega
        exact h (pair 0 3) (by simp [Full.all,layers,bank,base]) 0 (Or.inl rfl) i (Or.inr e) a

lemma xy_block (h : ∀ A ∈ g.all, Proper g.width A)
    (w : g.width = t+3) (x : X t ∈ g.all) (y : Y t ∈ g.all) : Block g := by
  refine ⟨h,?_,by omega⟩
  intro p f a i hi
  have all : ∀ j, j < t+2 → p j := fun j hj => f _ x 0 (by change 0 < t+2; omega) j hj a
  by_cases hl : i < t+2
  · exact all _ hl
  · exact f _ y _ (Or.inl rfl) i (Or.inr (by omega)) (all _ (by omega))

lemma above_block (h : Block g) : Block (above g) := by
  let t := g.width
  refine ⟨?_,?_,by change 1 < g.width+4; omega⟩
  · intro A ha
    simp only [above,Full.all,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
    change Proper (t+4) A
    rcases ha with (ha | rfl | rfl | rfl) | ha
    · exact more (h.1 _ (List.mem_append_left _ ha)) (by omega)
    · exact prefix_ok (by omega) (by omega)
    · exact pair_ok (by omega) (by omega) 0 (by omega) (by omega) (by omega)
    · exact pair_ok (by omega) (by omega) 0 (by omega) (by omega) (by omega)
    · exact more (h.1 _ (List.mem_append_right _ ha)) (by omega)
  · intro p f a i hi
    change i < t+4 at hi
    have all : ∀ j, j < t+2 → p j := fun j hj =>
      f (X t) (by simp [above,Full.all,t]) 0 (by change 0 < t+2; omega) j hj a
    by_cases he : i < t+2
    · exact all i he
    have hc := f (Y t) (by simp [above,Full.all,t]) _ (Or.inl rfl) _ (Or.inr rfl) (all _ (by omega))
    exact f (Z t) (by simp [above,Full.all,t]) _ (Or.inl rfl) i (by
      change i = t+2 ∨ i = t+3
      omega) hc

lemma layers_block (r : Bool) (k : ℕ) : Block (layers r k) := by
  induction k with
  | zero => exact base_block r
  | succ k ih => rw [layer_succ]; exact above_block ih

lemma mid_block (h : Block g) : Block (middleOf g) := by
  apply xy_block _ rfl (by simp [Full.all,middleOf]) (by simp [Full.all,middleOf])
  intro A ha
  simp only [middleOf,Full.all,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
  change Proper (g.width+3) A
  rcases ha with (ha | rfl | rfl) | rfl | ha
  · exact more (h.1 _ (List.mem_append_left _ ha)) (by omega)
  · exact prefix_ok (by omega) (by omega)
  · exact pair_ok (by omega) (by omega) 0 (by omega) (by omega) (by omega)
  · exact prefix_ok (by omega) (by omega)
  · exact more (h.1 _ (List.mem_append_right _ ha)) (by omega)

lemma side_block (h : Block g) : Block (side g) := by
  apply xy_block _ rfl (by simp [Full.all,side]) (by simp [Full.all,side])
  intro A ha
  simp only [side,Full.all,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
  change Proper (g.width+3) A
  rcases ha with (ha | rfl) | rfl | rfl | ha
  · exact more (h.1 _ (List.mem_append_left _ ha)) (by omega)
  · exact pair_ok (by omega) (by omega) 0 (by omega) (by omega) (by omega)
  · exact ⟨fun i hi => by change i = g.width+2 at hi; omega,
      ⟨0,by omega,by change 0 ≠ g.width+2; omega⟩,_,rfl⟩
  · exact prefix_ok (by omega) (by omega)
  · exact more (h.1 _ (List.mem_append_right _ ha)) (by omega)

lemma cap_block (k : ℕ) : Block (K k) := by
  have h := layers_block true k
  have m : 4 ≤ width k := by unfold width; omega
  refine ⟨?_,?_,by change 1 < width k+1; omega⟩
  · intro A ha
    simp only [K,Full.all,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
    change Proper (width k+1) A
    rcases ha with ha | rfl | rfl
    · exact more (h.1 _ (List.mem_append_left _ ha)) (Nat.lt_succ_self _)
    · exact ⟨fun i hi => Nat.lt_succ_of_le hi.2,
        ⟨0,by omega,fun hi => by have := hi.1; omega⟩,width k,by omega,le_rfl⟩
    · exact prefix_ok (Nat.lt_succ_self _) (by omega)
  · intro p f a i hi
    have all : ∀ j, j < width k → p j := fun j hj =>
      f (below (width k)) (by simp [Full.all,K]) 0 (by change 0 < width k; omega) j hj a
    by_cases hi' : i < width k
    · exact all _ hi'
    · change i < width k+1 at hi
      exact f (star (width k)) (by simp [Full.all,K]) 3 ⟨le_rfl,by omega⟩ i ⟨by omega,by omega⟩
        (all 3 (by omega))

lemma low (h : Block g) : Within (below g.width) g.all :=
  fun _ ha _ hi => (h.1 _ ha).1 _ hi

lemma all_proper (h : Block g) (ha : A ∈ g.black) : Proper g.width A :=
  h.1 _ (List.mem_append_left _ ha)

lemma first_self (h : Block g) : First g.black g.red g := by
  exact ⟨h,[],[],by simp,by simp,by simp⟩

end PersistentPhylogeny.Expanded
