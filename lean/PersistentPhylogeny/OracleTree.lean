module

public import PersistentPhylogeny.Reconstruction

@[expose] public section

namespace PersistentPhylogeny.Decision

variable {X Y Z : Type}

/-- Relabel leaves using exactly the positive replies seen on the path.
No oracle is accessible to the labelling function. -/
def decorate (out : List X → Y → Z) : Decision X Y → Decision X Z
  | .stop y => .stop (out [] y)
  | .ask x k => .ask x (fun v =>
      decorate (fun xs y => out (if v then x :: xs else xs) y) (k v))

lemma decorate_run (out : List X → Y → Z) (t : Decision X Y) (f : X → Bool) :
    run f (decorate out t) = ((run f t).1, out ((run f t).1.filter f) (run f t).2) := by
  induction t generalizing out with
  | stop => rfl
  | ask x k ih =>
    cases he : f x <;> simp only [decorate, run, he, ih, List.filter_cons, Bool.false_eq_true,
      ↓reduceIte]

end PersistentPhylogeny.Decision

namespace PersistentPhylogeny.Hereditary

open Decision

variable {n m : ℕ} {A : Fin m → Bool} {M : Fin n → Fin m → Bool}
  {F : Finset (Fin m)} {L : Rule (Fin m) n}

/-- Smallest downward closed family containing the affirmative replies. -/
def known (ys : List (Query m n)) : Rule (Fin m) n :=
  fun i b => decide (b = ∅ ∨ ∃ x ∈ ys, x.1 = i ∧ b ⊆ x.2)

lemma known_down (F : Finset (Fin m)) (ys : List (Query m n)) : Downward F (known ys) := by
  intro i _
  refine ⟨by simp [known], ?_⟩
  intro a b hab hb
  apply decide_eq_true
  rcases of_decide_eq_true hb with h | ⟨x,hx,hi,hs⟩
  · exact Or.inl (Finset.Subset.antisymm (h ▸ hab) (Finset.empty_subset _))
  · exact Or.inr ⟨x,hx,hi,Finset.Subset.trans hab hs⟩

lemma known_sub (hd : Downward F L) (xs : List (Query m n))
    (i : Fin m) (hi : i ∈ F) (b : Rows n)
    (h : known (xs.filter (Function.uncurry L)) i b = true) : L i b = true := by
  rcases of_decide_eq_true h with rfl | ⟨⟨j,d⟩,hx,he,hs⟩
  · exact (hd _ hi).1
  · change j = i at he
    subst j
    exact (hd _ hi).2 _ _ hs (List.mem_filter.mp hx).2

lemma same_trace (hd : Downward F L) {S : Fin m → Rows n} {t : Program m n}
    (h : LegalLog F S (exec L t).1) :
    exec L t = exec (known ((exec L t).1.filter (Function.uncurry L))) t := by
  apply Decision.agree
  intro x hx
  have hi := (h x hx).1
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hy
    exact decide_eq_true (Or.inr ⟨x,List.mem_filter.mpr ⟨hx,hy⟩,rfl,Finset.Subset.rfl⟩)
  · exact known_sub hd _ _ hi _

noncomputable def label (A : Fin m → Bool) (M : Fin n → Fin m → Bool)
    (ys : List (Query m n)) (v : Bool) : Option (CompactTree n m A) := by
  classical
  exact if h : v = true ∧ ∃ T : CompactTree n m A, Output M (known ys) T then
    some (Classical.choose h.2) else none

/-- Uniform query bound for all loss oracles on a fixed matrix. The output
is part of the leaf of the decision tree, not a second oracle computation. -/
theorem reconstruction_queries (A : Fin m → Bool) (M : Fin n → Fin m → Bool) :
    ∃ t : Decision (Query m n) (Option (CompactTree n m A)),
    ∀ L, Downward (inactive A) L →
      let r := run (Function.uncurry L) t
      r.1.length ≤ 4*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧ ∀ T, r.2 = some T → Output M L T := by
  classical
  obtain ⟨t,ht⟩ := linear_queries (inactive A) (support M) (activeZeroSets A M)
  refine ⟨decorate (label A M) t, ?_⟩
  intro L hd
  obtain ⟨⟨hl,he⟩,hb⟩ := ht L hd
  let ys := (exec L t).1.filter (Function.uncurry L)
  have hs : exec L t = exec (known ys) t := same_trace hd hl
  have hc : (inactive A).card ≤ m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (inactive A))
  have iffTree := he.trans (hereditary_pairs hd M).symm
  have out : (exec L t).2 = true → ∃ T : CompactTree n m A, Output M (known ys) T := by
    intro hy
    have hy' : (exec (known ys) t).2 = true := by rw [← hs]; exact hy
    exact reconstruct (known_down _ _) ((ht (known ys) (known_down _ _)).1.2.mp hy')
  rw [decorate_run]
  change (exec L t).1.length ≤ 4*m ∧ LegalLog (inactive A) (support M) (exec L t).1 ∧
    ((label A M ys (exec L t).2).isSome ↔ TreeExists A M L) ∧
      ∀ T, label A M ys (exec L t).2 = some T → Output M L T
  refine ⟨by omega,hl,?_⟩
  unfold label
  split
  next h =>
    refine ⟨iff_of_true rfl (iffTree.mp h.1), ?_⟩
    intro T hT
    have eq := Option.some_injective _ hT
    subst T
    obtain ⟨hb',hv,hr⟩ := Classical.choose_spec h.2
    exact ⟨hb',hv,fun i hi v hv' => known_sub hd _ i hi _ (hr i hi v hv')⟩
  next h =>
    have hn : ¬ TreeExists A M L := fun w => h ⟨iffTree.mpr w,out (iffTree.mpr w)⟩
    simp [hn]

end PersistentPhylogeny.Hereditary
