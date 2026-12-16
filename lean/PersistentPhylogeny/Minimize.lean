module

public import PersistentPhylogeny.Greedy
public import PersistentPhylogeny.Reconstruction

@[expose] public section

/-! Polynomially many feasibility trials suffice for reconstruction.
A mask is indexed by supports so that copies share the final loss.
A failed deletion remains impossible under every later restriction. -/
namespace PersistentPhylogeny.Minimize

open Hereditary

abbrev Mask (n : ℕ) := Rows n → Rows n
abbrev Cell (n : ℕ) := Rows n × Fin n

variable {n m : ℕ}

def cut (B : Mask n) (p : Cell n) : Mask n :=
  fun X => if X = p.1 then (B X).erase p.2 else B X

def sweep (f : Mask n → Bool × ℕ) : List (Cell n) → Mask n → Mask n × ℕ
  | [], B => (B,0)
  | p :: ps, B =>
    let C := cut B p
    let h := f C
    let r := sweep f ps (if h.1 then C else B)
    (r.1,h.2+r.2)

def Below (C B : Mask n) : Prop := ∀ X, C X ⊆ B X

lemma cut_le (B : Mask n) (p : Cell n) : Below (cut B p) B := by
  intro X
  unfold cut
  split
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

lemma below_cut {B C : Mask n} {p : Cell n} (hs : Below C B) (hn : p.2 ∉ C p.1) :
    Below C (cut B p) := by
  intro X
  unfold cut
  split
  next h =>
    subst X
    intro r hr
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hr),hs _ hr⟩
  next => exact hs _

theorem sweep_spec (f : Mask n → Bool × ℕ) (k : ℕ)
    (hm : ∀ C B, Below C B → (f C).1 = true → (f B).1 = true)
    (hc : ∀ C, (f C).2 ≤ k) (xs : List (Cell n)) (B : Mask n) (hb : (f B).1 = true) :
    let z := sweep f xs B
    Below z.1 B ∧ (f z.1).1 = true ∧ z.2 ≤ xs.length*k ∧
    ∀ C, Below C z.1 → (f C).1 = true → ∀ p ∈ xs, p.2 ∈ z.1 p.1 → p.2 ∈ C p.1 := by
  induction xs generalizing B with
  | nil =>
    exact ⟨fun _ => Finset.Subset.rfl,hb,Nat.zero_le _,fun _ _ _ _ hp => (List.not_mem_nil hp).elim⟩
  | cons p xs ih =>
    let D := if (f (cut B p)).1 then cut B p else B
    have hD : Below D B := by
      unfold D
      split
      · exact cut_le _ _
      · exact fun _ => Finset.Subset.rfl
    have hy : (f D).1 = true := by
      unfold D
      split
      · assumption
      · exact hb
    obtain ⟨hs,hf,hw,hmin⟩ := ih D hy
    have ht : Below (sweep f xs D).1 B := fun X => Finset.Subset.trans (hs X) (hD X)
    refine ⟨ht,hf,?_,?_⟩
    · change (f (cut B p)).2 + (sweep f xs D).2 ≤ (p :: xs).length*k
      rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm _ k]
      exact Nat.add_le_add (hc _) hw
    intro C hC hgood q hq hmem
    rcases List.mem_cons.mp hq with he | he
    · subst q
      by_contra hn
      have hcb : Below C B := fun X => Finset.Subset.trans (hC X) (ht X)
      have hh := hm C (cut B p) (below_cut (p := p) hcb hn) hgood
      have hu : p.2 ∈ D p.1 := hs p.1 hmem
      have hp : D = cut B p := by simp [D, hh]
      rw [hp] at hu
      simp [cut] at hu
    · exact hmin C hC hgood q he hmem

variable {A : Fin m → Bool} {M : Fin n → Fin m → Bool} {L : Rule (Fin m) n}

def limited (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (B : Mask n) : Rule (Fin m) n :=
  fun i D => L i D && decide (D ⊆ B (support M i))

lemma limits (hd : Downward (inactive A) L) (M : Fin n → Fin m → Bool) (B : Mask n) :
    Downward (inactive A) (limited M L B) := by
  intro i hi
  refine ⟨by simp [limited,(hd i hi).1],?_⟩
  intro X Y hxy h
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp h
  exact (Bool.and_eq_true _ _).mpr ⟨(hd i hi).2 _ _ hxy h₁,
    decide_eq_true (Finset.Subset.trans hxy (of_decide_eq_true h₂))⟩

def trial (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (B : Mask n) :
    Bool × ℕ :=
  let g := limited M L B
  let h := Greedy.loop (m+1) (support M) g (inactive A)
  (h.1 && (checkedClose (inactive A) (support M) (activeZeroSets A M) g).isSome,h.2+1)

theorem trial_spec (hd : Downward (inactive A) L) (M : Fin n → Fin m → Bool) (B : Mask n) :
    ((trial A M L B).1 = true ↔
      Feasible (inactive A) (support M) (activeZeroSets A M) (limited M L B)) ∧
    (trial A M L B).2 ≤ m*m+1 := by
  have hk : (inactive A).card ≤ m := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (inactive A))
  have h := limits hd M B
  obtain ⟨he,hc⟩ := Greedy.loop_spec (m+1) h (by omega) (support M)
  constructor
  · simp only [trial,Bool.and_eq_true,he]
    exact (extension h _ _).symm
  · exact Nat.succ_le_succ (hc.trans (Nat.mul_le_mul_right _ hk))

lemma trial_mono (hd : Downward (inactive A) L) (M : Fin n → Fin m → Bool)
    (C B : Mask n) (hs : Below C B) (hc : (trial A M L C).1 = true) :
    (trial A M L B).1 = true := by
  obtain ⟨b,h⟩ := (trial_spec hd M C).1.mp hc
  apply (trial_spec hd M B).1.mpr
  refine ⟨b,?_,h.2⟩
  intro i hi
  obtain ⟨hdj,ht⟩ := h.1 i hi
  obtain ⟨hl,hu⟩ := (Bool.and_eq_true _ _).mp ht
  exact ⟨hdj,(Bool.and_eq_true _ _).mpr
    ⟨hl,decide_eq_true (Finset.Subset.trans (of_decide_eq_true hu) (hs _))⟩⟩

def cells (M : Fin n → Fin m → Bool) : List (Cell n) :=
  (List.finRange m).flatMap (fun i => (List.finRange n).map (Prod.mk (support M i)))

lemma cells_length (M : Fin n → Fin m → Bool) : (cells M).length = m*n := by
  have h : ∀ xs : List (Fin m),
      (xs.flatMap (fun i => (List.finRange n).map (Prod.mk (support M i)))).length = xs.length*n := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,ih,
        List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [cells,h,List.length_finRange]

lemma mem_cells (M : Fin n → Fin m → Bool) (i : Fin m) (r : Fin n) :
    (support M i,r) ∈ cells M :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨r,List.mem_finRange _,rfl⟩⟩

lemma output_of_minimal (hd : Downward (inactive A) L) {D : Mask n}
    (hgood : (trial A M L D).1 = true)
    (hmin : ∀ C, Below C D → (trial A M L C).1 = true →
      ∀ p ∈ cells M, p.2 ∈ D p.1 → p.2 ∈ C p.1) :
    Output M L (buildCompactTree A M D) := by
  obtain ⟨B,hB⟩ := (trial_spec hd M D).1.mp hgood
  obtain ⟨b,hb,hc⟩ := normalize (limits hd M D) hB
  let C : Mask n := fun X => b X ∩ D X
  have sub : ∀ i ∈ inactive A, b (support M i) ⊆ D (support M i) :=
    fun i hi => of_decide_eq_true ((Bool.and_eq_true _ _).mp (hc i hi)).2
  have ht : (trial A M L C).1 = true := by
    apply (trial_spec hd M C).1.mpr
    refine ⟨fun i => b (support M i),?_,hb.2.mono ?_⟩
    · intro i hi
      exact ⟨hb.1 _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩),(Bool.and_eq_true _ _).mpr
        ⟨((Bool.and_eq_true _ _).mp (hc i hi)).1,decide_eq_true
          (Finset.subset_inter Finset.Subset.rfl (sub i hi))⟩⟩
    · unfold events
      rw [Finset.image_image,Finset.image_image]
      exact Finset.Subset.rfl
  have eq : ∀ X ∈ inactiveSupports A M, D X = b X := by
    intro X hX
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hX
    refine Finset.Subset.antisymm ?_ (sub i hi)
    intro r hr
    exact (Finset.mem_inter.mp (hmin C (fun _ => Finset.inter_subset_right)
      ht _ (mem_cells M i r) hr)).1
  refine assemble hd ?_ ?_
  · refine ⟨fun X hX => by rw [eq X hX]; exact hb.1 _ hX,?_⟩
    have h₁ : (inactiveSupports A M).image (fun X => X ∪ D X) =
        (inactiveSupports A M).image (fun X => X ∪ b X) :=
      Finset.image_congr (fun X hX => by rw [eq X hX])
    have h₂ : (inactiveSupports A M).image D = (inactiveSupports A M).image b :=
      Finset.image_congr (fun X hX => eq X hX)
    rw [h₁,h₂]
    exact hb.2
  · intro i hi
    rw [eq _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)]
    exact ((Bool.and_eq_true _ _).mp (hc i hi)).1

def build (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) :
    Option (CompactTree n m A) × ℕ :=
  let f := trial A M L
  let a := f (fun _ => Finset.univ)
  if a.1 then
    let r := sweep f (cells M) (fun _ => Finset.univ)
    (some (buildCompactTree A M r.1),a.2+r.2)
  else (none,a.2)

theorem build_spec (A : Fin m → Bool) (M : Fin n → Fin m → Bool)
    (L : Rule (Fin m) n) (hd : Downward (inactive A) L) :
    ((build A M L).1.isSome ↔ TreeExists A M L) ∧
    (∀ T, (build A M L).1 = some T → Output M L T) ∧
    (build A M L).2 ≤ (m*n+1)*(m*m+1) := by
  let U : Mask n := fun _ => Finset.univ
  obtain ⟨he,hw⟩ := trial_spec hd M U
  have hu : limited M L U = L := by
    funext i D
    simp [limited,U]
  rw [hu,← hereditary_pairs hd M] at he
  have eq : (m*n+1)*(m*m+1) = (m*m+1) + m*n*(m*m+1) := by ring
  unfold build
  dsimp only
  by_cases ht : (trial A M L U).1 = true
  · have ht' : (trial A M L (fun _ => Finset.univ)).1 = true := ht
    simp only [ht', ↓reduceIte]
    obtain ⟨_,hg,hcost,hm⟩ := sweep_spec (trial A M L) (m*m+1)
      (trial_mono hd M) (fun D => (trial_spec hd M D).2) (cells M) U ht
    rw [cells_length] at hcost
    refine ⟨iff_of_true rfl (he.mp ht),?_,?_⟩
    · intro T hT
      have heq := Option.some_injective _ hT
      subst T
      exact output_of_minimal hd hg hm
    · rw [eq]
      exact Nat.add_le_add hw hcost
  · have ht' : ¬ (trial A M L (fun _ => Finset.univ)).1 = true := ht
    simp only [ht']
    refine ⟨iff_of_false Bool.false_ne_true (mt he.mpr ht),?_,?_⟩
    · intro T heq
      contradiction
    · rw [eq]
      exact hw.trans (Nat.le_add_right _ _)

end PersistentPhylogeny.Minimize
