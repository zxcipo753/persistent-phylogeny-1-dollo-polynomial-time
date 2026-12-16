module

public import PersistentPhylogeny.FullBlocks

@[expose] public section

namespace PersistentPhylogeny.Expanded

open scoped Classical
variable {g : Full} {p q : Columns} {t : ℕ} {S : Mask}

lemma free_low (h : Block g) (he : g.width ≤ t) : Free (below t) g.all :=
  fun _ ha => Or.inl (fun _ hi => ((h.1 _ ha).1 _ hi).trans_le he)

lemma free_add {A U : Mask} {b r : Columns} (f : Free U (b++r)) (a : A ⊆ U ∨ Separate A U) :
    Free U (b++A::r) := by
  intro B hb
  rcases List.mem_append.mp hb with e | e
  · exact f _ (List.mem_append_left _ e)
  rcases List.mem_cons.mp e with rfl | e
  · exact a
  · exact f _ (List.mem_append_right _ e)

lemma drop_last {b r b' r' : Columns} {A : Mask} (h : Free A (b++r))
    (s : Sweep b r b' r') : Sweep (b++[A]) r b' r' := by
  apply Sweep.black (p := b) (q := []) A
  · simpa only [List.append_nil] using h
  · simpa only [List.append_nil] using s

lemma gain_x (h : Block g) : Gain (above g) (X g.width) g := by
  let t := g.width
  have eq : below (t+4) \ X t = Z t := by
    ext i
    change (i < t+4 ∧ ¬ i < t+2) ↔ i = t+2 ∨ i = t+3
    omega
  refine ⟨g.black,[Y t,Z t],g.black++[Y t,Z t],Z t::g.red,rfl,?_,?_⟩
  · change Sweep _ ((below (t+4) \ X t)::g.red) _ _
    rw [eq]
    exact .done _ _
  · refine ⟨h,[Y t,Z t],[Z t],rfl,rfl,?_⟩
    · intro A ha i hi
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with (rfl | rfl) | rfl
      · change i = t+1 ∨ i = t+2 at hi
        omega
      · change i = t+2 ∨ i = t+3 at hi
        omega
      · change i = t+2 ∨ i = t+3 at hi
        omega

lemma gain_z (h : Block g) : Gain (above g) (Z g.width) (middleOf g) := by
  let t := g.width
  have eq : below (t+4) \ Z t = X t := by
    ext i
    change (i < t+4 ∧ ¬ (i = t+2 ∨ i = t+3)) ↔ i < t+2
    omega
  refine ⟨g.black++[X t,Y t],[],_,_,by simp [above,t],?_,first_self (mid_block h)⟩
  change Sweep _ ((below (t+4) \ Z t)::g.red) _ _
  rw [eq,List.append_nil]
  exact .done _ _

lemma middle_x (h : Block g) : Gain (middleOf g) (X g.width) (side g) := by
  let t := g.width
  have eq : below (t+3) \ X t = singleBit (t+2) := by
    ext i
    change (i < t+3 ∧ ¬ i < t+2) ↔ i = t+2
    omega
  refine ⟨g.black,[Y t],_,_,rfl,?_,first_self (side_block h)⟩
  change Sweep _ ((below (t+3) \ X t)::_) _ _
  rw [eq]
  exact .done _ _

lemma lose_y (t : ℕ) : below (t+3) \ Y t = below (t+1) := by
  ext i
  change (i < t+3 ∧ ¬ (i = t+1 ∨ i = t+2)) ↔ i < t+1
  omega

lemma middle_y (h : Block g) : Gain (middleOf g) (Y g.width) g := by
  let t := g.width
  have f : Free (X t) (g.black++below (t+1)::g.red) :=
    free_add (free_low h (by change t ≤ t+2; omega))
      (Or.inl (fun _ hi => Nat.lt_succ_of_lt hi))
  refine ⟨g.black++[X t],[],_,_,by simp [middleOf,t],?_,first_self h⟩
  change Sweep _ ((below (t+3) \ Y t)::X t::g.red) _ _
  rw [lose_y,List.append_nil]
  apply drop_last
  · exact free_add (free_add (free_low h (by change t ≤ t+2; omega))
      (Or.inl (fun _ hi => hi))) (Or.inl (fun _ hi => Nat.lt_succ_of_lt hi))
  · apply Sweep.red (p := [below (t+1)]) (q := g.red) (X t) f
    exact Sweep.red (p := []) (q := g.red) (below (t+1)) (free_low h (by omega)) (.done _ _)

lemma side_y (h : Block g) : Gain (side g) (Y g.width) g := by
  let t := g.width
  let C := singleBit (t+2)
  have f : Free C (g.black++below (t+1)::g.red) := by
    apply free_add
    · intro A ha
      have le := (h.1 A ha).1
      right
      intro i hi he
      change i = g.width+2 at he
      have := le _ hi
      omega
    · right
      intro i hi he
      change i = t+2 at he
      change i < t+1 at hi
      omega
  refine ⟨g.black,[],_,_,rfl,?_,first_self h⟩
  change Sweep _ ((below (t+3) \ Y t)::C::X t::g.red) _ _
  rw [lose_y,List.append_nil]
  apply Sweep.red (p := [below (t+1)]) (q := X t::g.red) C
  · apply free_add
    · apply free_add
      · intro A ha
        exact f A (by
          rcases List.mem_append.mp ha with e | e
          · exact List.mem_append_left _ e
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ e))
      · right
        intro i hi e
        exact Nat.ne_of_lt (show i < t+2 from hi) e
    · exact f _ (List.mem_append_right _ List.mem_cons_self)
  · apply Sweep.red (p := [below (t+1)]) (q := g.red) (X t)
    · exact free_add (free_low h (by change t ≤ t+2; omega))
        (Or.inl (fun _ hi => Nat.lt_succ_of_lt hi))
    · exact Sweep.red (p := []) (q := g.red) (below (t+1)) (free_low h (by omega)) (.done _ _)

lemma cap_gain (k : ℕ) : Gain (K k) (star (width k)) (J k) := by
  have h := layers_block true k
  have eq : below (width k+1) \ star (width k) = below 3 := by
    ext i
    change (i < width k+1 ∧ ¬ (3 ≤ i ∧ i ≤ width k)) ↔ i < 3
    unfold width
    omega
  refine ⟨bank true k,[below (width k)],_,_,rfl,?_,first_self h⟩
  change Sweep _ ((below (width k+1) \ star (width k))::[]) _ _
  rw [eq]
  exact drop_last (free_low h le_rfl) (.done _ _)

def cutChild (g : Full) (S : Mask) (b : Columns) : Full :=
  ⟨g.width+3,b++[Y g.width],(below (g.width+3) \ S)::(side g).red⟩

lemma side_bad (h : Block g) (e : g.black = p++S::q) :
    Gain (side g) S (cutChild g S (p++q)) ∧
    ¬ Compatible (cutChild g S (p++q)).red := by
  let t := g.width
  let U := below (t+3) \ S
  have hs := all_proper h (show S ∈ g.black by rw [e]; simp)
  obtain ⟨i,hi⟩ := hs.2.2
  have li := hs.1 _ hi
  have hu : t ∈ U := ⟨by change t < t+3; omega,fun f => Nat.lt_irrefl _ (hs.1 _ f)⟩
  have hc : t+2 ∈ U := ⟨Nat.lt_succ_self _,fun f => by
    have v : t+2 < t := hs.1 _ f
    omega⟩
  have block : Block (cutChild g S (p++q)) := by
    apply xy_block _ rfl (by simp [Full.all,cutChild,side]) (by simp [Full.all,cutChild])
    intro A ha
    change A ∈ ((p++q)++[Y t])++U::(side g).red at ha
    rcases List.mem_append.mp ha with a | a
    · apply (side_block h).1
      apply List.mem_append_left
      change A ∈ g.black++[Y t]
      rw [e]
      rcases List.mem_append.mp a with a | a
      · apply List.mem_append.mpr
        left
        rcases List.mem_append.mp a with a | a
        · exact List.mem_append_left _ a
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ a)
      · exact List.mem_append_right _ a
    · rcases List.mem_cons.mp a with rfl | a
      · exact ⟨fun _ hb => hb.1,⟨i,by change i < g.width+3; omega,fun hb => hb.2 hi⟩,_,hu⟩
      · exact (side_block h).1 _ (List.mem_append_right _ a)
  constructor
  · refine ⟨p,q++[Y t],_,_,by simp [side,e,t],?_,first_self block⟩
    rw [← List.append_assoc]
    exact .done _ _
  · intro f
    have hit : t ∈ X t := by change t < t+2; omega
    have lo : i ∈ X t := by change i < g.width+2; omega
    have hx : X t ∈ (cutChild g S (p++q)).red := by simp [cutChild,side,t]
    rcases f U List.mem_cons_self (X t) hx with a | a | a
    · exact Nat.lt_irrefl _ (a hc)
    · exact (a lo).2 hi
    · exact a _ hu hit

end PersistentPhylogeny.Expanded
