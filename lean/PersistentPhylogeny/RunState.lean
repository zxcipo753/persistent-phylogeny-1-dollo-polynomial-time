module

public import PersistentPhylogeny.Uniform
public import PersistentPhylogeny.ForestSearch
public import PersistentPhylogeny.IntervalCrossing

@[expose] public section

/-! Global state for the two accounting schedules. A row profile is
used only for the preliminary class count. Vectors and oracle addresses
throughout the run use the original indices. The empty clade and the
whole ground set are permanent sentinels. -/
namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ}

abbrev Bank (n m : ℕ) := Fin n → Fin m → Bool

structure Store (n m : ℕ) where
  H : Family n
  live : Rows m

def Saturated (M : Bank n m) (D : Rows n) :=
  ∀ x y, M x = M y → x ∈ D → y ∈ D

def profiles (M : Bank n m) := Finset.univ.image M

def Small (M : Bank n m) := (profiles M).card ≤ 2*m+1

def limit (n m : ℕ) := 8 * min n m

variable {M : Bank n m} {A : Fin m → Bool} {L : Rule (Fin m) n}
  {D E : Rows n} {s t : Store n m}

lemma Saturated.union (a : Saturated M D) (b : Saturated M E) :
    Saturated M (D ∪ E) := by
  intro x y h hx
  exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp (a x y h) (b x y h))

lemma Saturated.diff (a : Saturated M D) (b : Saturated M E) :
    Saturated M (D \ E) := by
  intro x y h hx
  obtain ⟨u,v⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨a x y h u,mt (b y x h.symm) v⟩

lemma column (M : Bank n m) (i : Fin m) : Saturated M (support M i) := by
  intro x y h hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrFun h i).symm.trans
    (Finset.mem_filter.mp hx).2⟩

lemma small_of_tree (hd : Downward (inactive A) L) (h : TreeExists A M L) : Small M := by
  obtain ⟨T,hk,hv,_⟩ := reconstruct hd (tree_forward hd h)
  have sub : profiles M ⊆ Finset.univ.image T.state := by
    intro d h'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h'
    exact Finset.mem_image.mpr ⟨T.rowVertex x,Finset.mem_univ _,funext (hv.realizes x)⟩
  have hle := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_univ,Fintype.card_fin] at hle
  unfold Small
  omega

lemma picture (a : Saturated M D) (h : Disjoint D E) :
    Disjoint (D.image M) (E.image M) := by
  rw [Finset.disjoint_left]
  intro z hz ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp ht
  exact Finset.disjoint_left.mp h (a x y e.symm hx) hy

structure Base (M : Bank n m) (s : Store n m) : Prop where
  lam : Laminar s.H
  zero : ∅ ∈ s.H
  top : Finset.univ ∈ s.H
  sat : ∀ D ∈ s.H, Saturated M D
  quiet : ∀ D ∈ s.H, Quiet s.live (support M) D

lemma Base.shrink (h : Base M s) {G : Rows m} (hg : G ⊆ s.live) :
    Base M ⟨s.H,G⟩ :=
  ⟨h.lam,h.zero,h.top,h.sat,fun d hd i hi => h.quiet d hd i (hg hi)⟩

lemma Base.bound (hs : Small M) (hn : 0 < n) (hm : 0 < m) (h : Base M s) :
    s.H.card ≤ limit n m := by
  let K := s.H.erase ∅
  let f := fun D : Rows n => D.image M
  have hk := h.lam.mono (Finset.erase_subset ∅ s.H)
  have pos : ∀ D ∈ K, D.Nonempty := fun _ hd =>
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hd).1
  have hl : Laminar (K.image f) := by
    intro X hx Y hy
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hy
    apply (not_crosses_iff _ _).mpr
    rcases (not_crosses_iff _ _).mp (hk d hd e he) with a | a | a
    · exact Or.inl (Finset.image_subset_image a)
    · exact Or.inr (Or.inl (Finset.image_subset_image a))
    · exact Or.inr (Or.inr (picture (h.sat d (Finset.mem_of_mem_erase hd)) a))
  have back : ∀ d ∈ K, ∀ e ∈ K, f d = f e → d ⊆ e := by
    intro d _ e he eq x hx
    have hx' : M x ∈ f e := eq ▸ (show M x ∈ f d from Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hx'
    exact h.sat _ (Finset.mem_of_mem_erase he) y x ey hy
  have eq : (K.image f).card = K.card :=
    Finset.card_image_iff.mpr (fun d hd e he heq =>
      Finset.Subset.antisymm (back d hd e he heq) (back e he d hd heq.symm))
  have hb := card_laminar_subset_le (profiles M) (K.image f) hl (by
    intro d hd
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.image_subset_image (Finset.subset_univ e)) (by
    intro d hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    exact (pos _ he).image M)
    (show (profiles M).Nonempty from ⟨M ⟨0,hn⟩,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩)
  have ha := card_laminar_fin_le K hk pos
  have hc : K.card+1 = s.H.card := Finset.card_erase_add_one h.zero
  unfold Small at hs
  unfold limit
  omega

/-- Old columns need no rescanning. Their two recorded nodes remain
available in every larger hierarchy. -/
def Saved (M : Bank n m) (L : Rule (Fin m) n) (H : Family n) (i : Fin m) :=
  ∃ b ∈ H, support M i ∪ b ∈ H ∧ Disjoint b (support M i) ∧ L i b = true

def Extends (M : Bank n m) (L : Rule (Fin m) n) (s t : Store n m) :=
  s.H ⊆ t.H ∧ t.live ⊆ s.live ∧ ∀ i ∈ s.live, i ∉ t.live → Saved M L t.H i

lemma Saved.mono {H K : Family n} {i : Fin m} (h : Saved M L H i) (hs : H ⊆ K) :
    Saved M L K i := by
  obtain ⟨b,hb,hg,hd,hy⟩ := h
  exact ⟨b,hs hb,hs hg,hd,hy⟩

lemma unchanged (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m) :
    Extends M L s s := ⟨Finset.Subset.rfl,Finset.Subset.rfl,fun _ h hn => (hn h).elim⟩

lemma Extends.trans {u : Store n m} (a : Extends M L s t) (b : Extends M L t u) :
    Extends M L s u := by
  refine ⟨Finset.Subset.trans a.1 b.1,Finset.Subset.trans b.2.1 a.2.1,?_⟩
  intro i hi hn
  by_cases g : i ∈ t.live
  · exact b.2.2 _ g hn
  · exact (a.2.2 _ hi g).mono b.1

def Possible (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m) :=
  Feasible s.live (support M) ∅ L

lemma Extends.back (a : Extends M L s t) (ht : Base M t)
    (hd : Downward s.live L) (hp : Possible M L t) : Possible M L s := by
  obtain ⟨b,hb⟩ := quiet_extension (hd.mono a.2.1) hp ht.lam ht.quiet
  have ex : ∀ i, ∃ z, i ∈ s.live → i ∉ t.live →
      (Disjoint z (support M i) ∧ L i z = true) ∧ support M i ∪ z ∈ t.H ∧ z ∈ t.H := by
    intro i
    by_cases hg : i ∈ s.live ∧ i ∉ t.live
    · obtain ⟨z,hz,hu,hj,hy⟩ := a.2.2 i hg.1 hg.2
      exact ⟨z,fun _ _ => ⟨⟨hj,hy⟩,hu,hz⟩⟩
    · exact ⟨∅,fun h g => (hg ⟨h,g⟩).elim⟩
  exact restore hb (fun i => Classical.choose (ex i)) (fun i => Classical.choose_spec (ex i))

def initial (A : Fin m → Bool) (n : ℕ) : Store n m := ⟨{∅,Finset.univ},inactive A⟩

lemma initial_base (A : Fin m → Bool) (M : Bank n m) : Base M (initial A n) := by
  have aux : ∀ d ∈ (initial A n).H, d = ∅ ∨ d = Finset.univ := by
    simp [initial]
  refine ⟨?_,by simp [initial],by simp [initial],?_,?_⟩
  · intro d hd e _
    rcases aux d hd with rfl | rfl
    · exact not_crosses_empty_left _
    · exact not_crosses_univ_left _
  · intro d hd x y _ hx
    rcases aux d hd with rfl | rfl
    · exact (Finset.notMem_empty _ hx).elim
    · exact Finset.mem_univ _
  · intro d hd i _
    rcases aux d hd with rfl | rfl
    · exact not_crosses_empty_left _
    · exact not_crosses_univ_left _

end PersistentPhylogeny.Run
