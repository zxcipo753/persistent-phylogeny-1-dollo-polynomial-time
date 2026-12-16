module

public import PersistentPhylogeny.Prefix
public import PersistentPhylogeny.Reconstruction

@[expose] public section

namespace PersistentPhylogeny.Intervals

open Hereditary

variable {n m : ℕ}

def masked (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (r : Fin n) (i : Fin m) :=
  if A i then false else M r i

lemma mask_support (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (i : Fin m) :
    support (masked A M) i = if A i then ∅ else support M i := by
  ext r
  cases h : A i <;> simp [support,masked,h]

theorem inactive_projection (A : Fin m → Bool) (M : Fin n → Fin m → Bool) :
    HasZeroRootPersistentTree n m (masked A M) ↔ Phi (inactiveSupports A M) ∅ := by
  rw [lemma2_zero_root]
  constructor
  · intro h
    refine Phi.mono ?_ Finset.Subset.rfl h
    intro X hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    simp [mask_support,(Finset.mem_filter.mp hi).2]
  · intro h
    apply (phi_erase_empty_iff _ _).mpr
    refine Phi.mono ?_ (Finset.erase_subset _ _) h
    intro X hx
    obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    cases hi : A i
    · exact Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,by simp [mask_support,hi]⟩
    · exact (hne (by simp [mask_support,hi])).elim

/-- A single ordinary zero-root call on the inactive submatrix, with
the other columns cleared to keep the original indexing. -/
theorem one_call (A : Fin m → Bool) (M : Fin n → Fin m → Bool) :
    let answer := recognize n m (fun _ => false) (masked A M)
    (answer.isSome ↔ Phi (inactiveSupports A M) ∅) ∧
    (answer = none → ∀ L, ¬ TreeExists A M L) ∧
    (answer.isSome → ∃ r : Fin n → ℕ, Function.Injective r ∧
      ∀ i ∈ inactive A, TwoRuns r (support M i)) := by
  have he := (theorem1_correctness (fun _ => false) (masked A M)).1.trans
    (inactive_projection A M)
  refine ⟨he,?_,?_⟩
  · intro hn L h
    obtain ⟨V,f,d,T,hr,_⟩ := h
    have hh := (lemma2_paired_columns A M).mp ⟨V,f,d,T,hr⟩
    have hx := he.mpr (Phi.mono Finset.Subset.rfl (Finset.empty_subset _) hh)
    rw [hn] at hx
    contradiction
  · intro hy
    obtain ⟨r,hr,h⟩ := two_runs _ (he.mp hy)
    exact ⟨r,hr,fun i hi => h _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩

end PersistentPhylogeny.Intervals
