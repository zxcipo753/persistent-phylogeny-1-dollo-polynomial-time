module

public import PersistentPhylogeny.RunPrefix

@[expose] public section

namespace PersistentPhylogeny.Run

open Hereditary SparseGraph Discovery
open scoped Classical

variable {n m : ℕ} {M : Bank n m} {s : Store n m} {W : Rows n}
  {u : Layout n} {l : List Label}

def searchLabels (n : ℕ) (A : List Label) : List Label × ℕ :=
  match A with
  | [] => ([],1)
  | z::_ =>
    let r := explore n A z
    (r.labels,r.work)

def fastCut (u : Layout n) (M : Bank n m) (l : List Label) (U : Rows n) :=
  let d := pad u U
  let z := EndpointBank.find (n+1) (d++l)
  let i := z.1.getD 0 - d.length
  let a := l.map (payload M)
  ((cover (a.take i),(a.drop i).headD ∅),z.2)

lemma cut_cost (u : Layout n) (M : Bank n m) (l : List Label) (U : Rows n) :
    (fastCut u M l U).2 ≤ 84+1176*n+1136*l.length := by
  have h := (EndpointBank.endpoint_prefix (n+1) (pad u U++l)).1
  rw [List.length_append] at h
  have := (pad_bounded u U).2
  exact h.trans (by omega)

lemma fast_eq (h : Exact u M l) (U : Rows n) (pos : U.Nonempty)
    (hc : U ⊆ cover (l.map (payload M))) :
    (fastCut u M l U).1 = cut U ∅ (l.map (payload M)) := by
  obtain ⟨_,p,t,q,e,hi,he⟩ := interval_cut u M l h U pos hc
  have ht : (p++t::q).take p.length = p := by simp
  have hd : (p++t::q).drop p.length = t::q := by simp
  rw [he]
  unfold fastCut
  simp only [hi,Option.getD_some,Nat.add_sub_cancel_left,e,ht,hd]
  rfl

def sparseChoices (u : Layout n) (M : Bank n m) (s : Store n m) (W : Rows n) :=
  let r := searchLabels n (table u M (assigned M s W))
  let v := cover (r.1.map (payload M))
  let start := r.2+128*(n+m+r.1.length)
  if v = W then
    let a := fastCut u M r.1 W
    if W \ a.1.1 ∈ s.H then
      let b := fastCut u M r.1 a.1.1
      (triple W b.1.1 b.1.2,start+a.2+b.2)
    else (triple W a.1.1 a.1.2,start+a.2)
  else ([v],start)

lemma labels_paid (hu : u.sparse = true) (h : FitsInput u M s.live)
    (b : Base M s) (o : OpenNode M s W) :
    let r := searchLabels n (table u M (assigned M s W))
    Exact u M r.1 ∧ r.1.map (payload M) = sequence u M (assigned M s W) ∧
    r.1.length ≤ 1+2*(n+m) ∧ r.2 ≤ 16+66*n+79*m := by
  let F := assigned M s W
  have fit : FitsInput u M F := fun a i hi => h a i (Finset.mem_filter.mp hi).1
  have pos : ∀ i ∈ F, (support M i).Nonempty :=
    fun i hi => (Local.ne b o (T := support M i) ⟨i,hi,rfl⟩).1
  have e := exact_sparse u M F hu fit pos
  have len : (table u M F).length ≤ m := by
    simpa only [hu,↓reduceIte,Nat.mul_one] using (input_labels u M F fit pos).2.1
  change Exact u M (searchLabels n (table u M F)).1 ∧ _
  unfold sequence
  dsimp only
  unfold F at *
  cases eq : table u M (assigned M s W) with
  | nil => exact ⟨⟨by simp [Bounded,searchLabels],by simp [searchLabels]⟩,rfl,
      Nat.zero_le _,by change 1 ≤ _; omega⟩
  | cons z zs =>
    rw [eq] at e len
    obtain ⟨w,r,g,_,_⟩ := discovery_order n (z::zs) e.1 z List.mem_cons_self
    have sub := follows (root := z.left.lo) g (fun _ hx => hx.symm ▸ Path.refl _)
    refine ⟨⟨fun a ha => e.1 a (sub _ ha).1,fun a ha => e.2 a (sub _ ha).1⟩,rfl,
      r.trans (by omega),w.trans (by omega)⟩

/-- The two padded searches use the same discovery order. The second
search may have a disconnected target. All three arrays of labels are
bounded before the branch is selected. -/
theorem sparse_preparation (u : Layout n) (M : Bank n m) (s : Store n m) (W : Rows n)
    (hn : 0 < n) (hm : 0 < m) (hu : u.sparse = true)
    (fit : FitsInput u M s.live) (b : Base M s) (o : OpenNode M s W) :
    (sparseChoices u M s W).1 = prepare u M s W ∧
    (sparseChoices u M s W).2 ≤ 12288*(n+m) := by
  let r := searchLabels n (table u M (assigned M s W))
  let l := r.1.map (payload M)
  obtain ⟨h,e,len,w⟩ := labels_paid hu fit b o
  have a : Order M s W l := by rw [show l = sequence u M (assigned M s W) from e]; exact sequence_order u b o fit
  have f := cut_cost u M r.1 W
  have g := cut_cost u M r.1 (fastCut u M r.1 W).1.1
  change r.1.length ≤ 1+2*(n+m) at len
  change r.2 ≤ 16+66*n+79*m at w
  have paid : r.2+128*(n+m+r.1.length)+(fastCut u M r.1 W).2+
      (fastCut u M r.1 (fastCut u M r.1 W).1.1).2 ≤ 12288*(n+m) := by omega
  constructor
  · rw [prepare,← e]
    change (sparseChoices u M s W).1 = propose s W l
    by_cases hw : cover l = W
    · have pos := (chain_virtual b o l a.chain a.ne).2.1
      have first := fast_eq h W (hw ▸ pos) hw.symm.subset
      obtain ⟨p,t,q,eq,hc,_,ht⟩ := cut_spec (cover l) l pos Finset.Subset.rfl
      have sub : cover p ⊆ cover l := by rw [eq]; exact cover_subset _ _
      obtain ⟨ap,ha,he⟩ := split_cover a.chain eq ht
      have np : p ≠ [] := by
        intro hp
        rw [hp,show cover ([] : List (Rows n)) = ∅ by simp [cover],Finset.empty_union] at he
        exact (ha.ne b o).2.2 (hw.symm.trans he).subset
      have second := fast_eq h (cover p) (chain_virtual b o p ap np).2.1 sub
      rw [hw] at hc
      change cut W ∅ (r.1.map (payload M)) = _ at hc
      have heq : cover (r.1.map (payload M)) = W := hw
      change (fastCut u M r.1 W).1 = cut W ∅ (r.1.map (payload M)) at first
      change (fastCut u M r.1 (cover p)).1 = cut (cover p) ∅ (r.1.map (payload M)) at second
      simp only [sparseChoices,propose,← show r = searchLabels n (table u M (assigned M s W))
        from rfl,l,heq,↓reduceIte,first,hc,second]
      split <;> rfl
    · have heq : cover (r.1.map (payload M)) ≠ W := hw
      simp only [sparseChoices,propose,← show r = searchLabels n (table u M (assigned M s W))
        from rfl,l,heq,↓reduceIte]
  · unfold sparseChoices
    dsimp only
    split
    · split
      · exact paid
      · exact (Nat.le_add_right _ _).trans paid
    · exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans paid

end PersistentPhylogeny.Run
