module

public import PersistentPhylogeny.FastPrep

@[expose] public section

/-! Dense first cover. Repeated discovery labels are pointer reads.
Each original support vector is fetched at most once during a scan. -/
namespace PersistentPhylogeny.Run

open Hereditary SparseGraph
open scoped Classical

variable {n m : ℕ}

def fetchCut (M : Bank n m) (U : Rows n) :
    List Label → Rows m → Rows n → (Rows n × Rows n) × ℕ
  | [], _, R => ((R,∅),2)
  | z::zs, F, R =>
    if h : z.id < m then
      let i : Fin m := ⟨z.id,h⟩
      if i ∈ F then
        let T := support M i
        if U ⊆ R ∪ T then ((R,T),16+16*n)
        else
          let a := fetchCut M U zs (F.erase i) (R ∪ T)
          (a.1,a.2+16+16*n)
      else
        let a := fetchCut M U zs F R
        (a.1,a.2+16)
    else
      let a := fetchCut M U zs F R
      (a.1,a.2+16)

lemma fetch_spec (M : Bank n m) (U : Rows n) (l : List Label) (F : Rows m) (R : Rows n)
    (h : ∀ i ∉ F, support M i ⊆ R) (miss : ¬ U ⊆ R) :
    let z := fetchCut M U l F R
    z.1 = cut U R (l.map (payload M)) ∧ z.2 ≤ 2+16*l.length+16*n*F.card := by
  induction l generalizing F R with
  | nil => exact ⟨rfl,Nat.le_add_right _ _⟩
  | cons z zs ih =>
    rw [fetchCut,List.map_cons,cut]
    have same := ih F R h miss
    rw [List.length_cons]
    split
    next good =>
      let i : Fin m := ⟨z.id,good⟩
      have e : payload M z = support M i := by simp only [payload,good,↓reduceDIte]; rfl
      rw [e]
      dsimp only
      split
      next hi =>
        have count : (F.erase i).card+1 = F.card := Finset.card_erase_add_one hi
        have w : 16*n*F.card = 16*n*(F.erase i).card+16*n := by
          rw [← count,Nat.mul_succ]
        split
        next => exact ⟨rfl,by omega⟩
        next no =>
          have h' : ∀ j ∉ F.erase i, support M j ⊆ R ∪ support M i := by
            intro j hj
            by_cases he : j = i
            · subst j
              exact Finset.subset_union_right
            · exact Finset.Subset.trans (h j (fun a => hj (Finset.mem_erase.mpr ⟨he,a⟩)))
                Finset.subset_union_left
          obtain ⟨he,hw⟩ := ih (F.erase i) _ h' no
          exact ⟨he,by dsimp only [i] at hw w; dsimp only; omega⟩
      next hi =>
        rw [Finset.union_eq_left.mpr (h i hi)]
        split
        next hit => exact (miss hit).elim
        next =>
          obtain ⟨he,hw⟩ := same
          exact ⟨he,by dsimp only; omega⟩
    next bad =>
      have e : payload M z = ∅ := by simp only [payload,bad,↓reduceDIte]
      rw [e,Finset.union_empty]
      split
      next hit => exact (miss hit).elim
      next =>
        obtain ⟨he,hw⟩ := same
        exact ⟨he,by dsimp only; omega⟩

theorem dense_cut (M : Bank n m) (U : Rows n) (l : List Label) (pos : U.Nonempty) :
    let a := fetchCut M U l Finset.univ ∅
    a.1 = cut U ∅ (l.map (payload M)) ∧
      a.2 ≤ 2+16*l.length+16*(n*m) := by
  have h := fetch_spec M U l Finset.univ ∅ (by simp)
    (fun sub => pos.ne_empty (Finset.subset_empty.mp sub))
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.mul_assoc] using h

/-- Size of the dense discovery order and the cost of two searches
even if both reach the last label. -/
theorem dense_preparation (u : Layout n) (M : Bank n m) (F : Rows m) (U V : Rows n)
    (hn : 0 < n) (hm : 0 < m) (hu : u.sparse = false)
    (hp : ∀ i ∈ F, (support M i).Nonempty) :
    let r := searchLabels n (table u M F)
    r.1.map (payload M) = sequence u M F ∧
    r.2+(fetchCut M U r.1 Finset.univ ∅).2+(fetchCut M V r.1 Finset.univ ∅).2
      ≤ 1024*((n+m)*min n m) := by
  have fit : FitsInput u M F := fun e => (Bool.false_ne_true (hu.symm.trans e)).elim
  obtain ⟨b,h,_,_⟩ := input_labels u M F fit hp
  have le : (table u M F).length ≤ n*m := by
    simpa only [hu,Bool.false_eq_true,↓reduceIte,Nat.mul_comm] using h
  have lo := Nat.le_mul_of_pos_right n hm
  have bound : n*m ≤ (n+m)*min n m := by
    rcases le_total n m with l | l
    · rw [min_eq_left l,Nat.mul_comm n m]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    · rw [min_eq_right l]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have cost (W : Rows n) (ls : List Label) :
      (fetchCut M W ls Finset.univ ∅).2 ≤ 2+16*ls.length+16*(n*m) := by
    by_cases he : W.Nonempty
    · exact (dense_cut M W ls he).2
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    induction ls with
    | nil => exact Nat.le_add_right _ _
    | cons z zs ih =>
      rw [fetchCut,List.length_cons]
      split
      next hi =>
        simp only [Finset.mem_univ,Finset.empty_subset,↓reduceIte]
        omega
      next =>
        dsimp only
        omega
  unfold sequence
  dsimp only
  cases e : table u M F with
  | nil =>
    change ([] : List (Rows n)) = [] ∧ 1+2+2 ≤ _
    exact ⟨rfl,by omega⟩
  | cons z zs =>
    rw [e] at b le
    obtain ⟨w,size,_,_,_⟩ := Discovery.discovery_order n _ b z List.mem_cons_self
    let l := (Discovery.explore n (z::zs) z).labels
    have x := cost U l
    have y := cost V l
    refine ⟨rfl,?_⟩
    change l.length ≤ 1+2*(n+(z::zs).length) at size
    change (Discovery.explore n (z::zs) z).work+(fetchCut M U l Finset.univ ∅).2+
      (fetchCut M V l Finset.univ ∅).2 ≤ _
    omega

def denseFirst (M : Bank n m) (l : List Label) (U : Rows n) :=
  if U.Nonempty then (fetchCut M U l Finset.univ ∅).1 else cut U ∅ (l.map (payload M))

lemma denseFirst_eq (M : Bank n m) (l : List Label) (U : Rows n) :
    denseFirst M l U = cut U ∅ (l.map (payload M)) := by
  unfold denseFirst
  split
  next h => exact (dense_cut M U l h).1
  next => rfl

def denseChoices (u : Layout n) (M : Bank n m) (s : Store n m) (W : Rows n) :=
  let l := (searchLabels n (table u M (assigned M s W))).1
  let v := cover (l.map (payload M))
  if v = W then
    let a := denseFirst M l W
    if W \ a.1 ∈ s.H then
      let z := denseFirst M l a.1
      triple W z.1 z.2
    else triple W a.1 a.2
  else [v]

lemma denseChoices_eq (u : Layout n) (M : Bank n m) (s : Store n m) (W : Rows n) :
    denseChoices u M s W = prepare u M s W := by
  have he : (searchLabels n (table u M (assigned M s W))).1.map (payload M) =
      sequence u M (assigned M s W) := by
    unfold sequence
    dsimp only
    cases table u M (assigned M s W) <;> rfl
  simp only [denseChoices,denseFirst_eq,he,prepare,propose]

variable {M : Bank n m} {s : Store n m} {W : Rows n}

def candidatesAt (u : Layout n) (M : Bank n m) (s : Store n m) (W : Rows n) :=
  if u.sparse then (sparseChoices u M s W).1 else denseChoices u M s W

lemma candidates_ok (u : Layout n) (hn : 0 < n) (hm : 0 < m)
    (b : Base M s) (o : OpenNode M s W) (fit : FitsInput u M s.live) :
    Refinements M s (candidatesAt u M s W) := by
  unfold candidatesAt
  split
  next h =>
    rw [(sparse_preparation u M s W hn hm h fit b o).1]
    exact prepare_ok u b o fit
  next =>
    rw [denseChoices_eq]
    exact prepare_ok u b o fit

end PersistentPhylogeny.Run
