module

public import PersistentPhylogeny.Joint
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-! A graph is given by its table of two endpoints per edge. An incidence is
an edge and a bit. Keeping isolated vertices costs four unused rows each.
The parameter d is b-1, the size of a private wing. -/
namespace PersistentPhylogeny.Matching

open Blocks Counterexamples

abbrev Ends (v e : ℕ) := Fin e → Bool → Fin v
abbrev Port (e : ℕ) := Fin e × Colour
abbrev Inc (e : ℕ) := Fin e × Bool
abbrev Slot (e : ℕ) := Port e × Bool
abbrev Column (e : ℕ) := Slot e × Bool
abbrev Aux (d : ℕ) := Option (Bool × Fin d)
abbrev Row (v e d : ℕ) := (Fin v × Fin 4) ⊕ (Port e × Aux d)

instance instDecidableEqRow (v e d : ℕ) : DecidableEq (Row v e d) := inferInstance

variable {v e d : ℕ}

def wing (d : ℕ) (s : Bool) : Finset (Aux d) :=
  Finset.univ.image (fun j => some (s,j))

def half (d : ℕ) (s : Bool) := insert none (wing d s)

def auxLoss (d : ℕ) (heavy s : Bool) : Finset (Aux d) :=
  if heavy = s then wing d (!s) else ∅

lemma wing_size (d : ℕ) (s : Bool) : (wing d s).card = d := by
  have hi : Function.Injective (fun j : Fin d => some (s,j)) :=
    fun _ _ he => congrArg Prod.snd (Option.some_injective _ he)
  rw [wing, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

lemma other_wing (s : Bool) : Disjoint (wing d (!s)) (half d s) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_insert.mp hy with h | h
  · contradiction
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  have h : s = !s := congrArg Prod.fst (Option.some_injective _ he)
  cases s <;> contradiction

lemma aux_valid (d : ℕ) (h : Bool) : Valid (half d) (auxLoss d h) := by
  have top : half d h ∪ auxLoss d h h = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    cases x with
    | none => exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    | some z =>
      obtain ⟨s,j⟩ := z
      by_cases he : s = h
      · subst s
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
      · have hn : s = !h := by cases h <;> cases s <;> simp_all
        simp only [auxLoss, ↓reduceIte, hn]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hl : Laminar ({∅, Finset.univ, half d (!h), wing d (!h)} : Finset (Finset (Aux d))) := by
    have hs : wing d (!h) ⊆ half d (!h) := Finset.subset_insert _ _
    have h₁ : Laminar ({wing d (!h)} : Finset (Finset (Aux d))) := by
      intro X hx Y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact not_crosses_self _
    exact ((h₁.insert (A := half d (!h)) (by
      intro X hx
      rw [Finset.mem_singleton.mp hx]
      exact not_crosses_of_superset hs)).insert
        (fun X _ => not_crosses_univ_left X)).insert (fun X _ => not_crosses_empty_left X)
  apply (valid_iff _ _).mpr
  constructor
  · intro s
    unfold auxLoss
    split
    · exact other_wing s
    · exact Finset.disjoint_empty_left _
  · apply hl.mono
    intro X hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
      by_cases he : h = s
      · subst s
        rw [top]
        simp
      · have hn : s = !h := by cases h <;> cases s <;> simp_all
        simp [auxLoss, hn]
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
      by_cases he : h = s
      · subst s
        simp [auxLoss]
      · simp only [auxLoss, he, ↓reduceIte]
        simp

lemma aux_heavy {B : Bool → Finset (Aux d)} (h : Valid (half d) B) :
    ∃ s, d ≤ (B s).card := by
  have aux : ∀ s, half d (!s) ∪ B (!s) ⊆ half d s ∪ B s → d ≤ (B s).card := by
    intro s hs
    calc d = (wing d (!s)).card := (wing_size d (!s)).symm
      _ ≤ (B s).card := by
        apply Finset.card_le_card
        intro x hx
        rcases Finset.mem_union.mp (hs (Finset.mem_union_left _ (Finset.mem_insert_of_mem hx))) with h' | h'
        · exact (Finset.disjoint_left.mp (other_wing s) hx h').elim
        · exact h'
  rcases (not_crosses_iff _ _).mp (h.2 false true).1 with h' | h' | h'
  · exact ⟨true, aux true h'⟩
  · exact ⟨false, aux false h'⟩
  · exact (Finset.disjoint_left.mp h' (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        (Finset.mem_union_left _ (Finset.mem_insert_self _ _))).elim

def vertexRow (e d : ℕ) (u : Fin v) (r : Fin 4) : Row v e d := .inl (u,r)
def edgeRow (v : ℕ) (p : Port e) (r : Aux d) : Row v e d := .inr (p,r)

lemma vertex_inj (e d : ℕ) (u : Fin v) : Function.Injective (vertexRow e d u) := by
  intro x y h
  simpa [vertexRow] using h

lemma edge_inj (v d : ℕ) (p : Port e) : Function.Injective (edgeRow (d := d) v p) := by
  intro x y h
  simpa [edgeRow] using h

def vertex (G : Ends v e) (p : Slot e) := G p.1.1 p.2

def supports (G : Ends v e) (d : ℕ) (c : Column e) : Finset (Row v e d) :=
  if c.2 then (half d c.1.2).image (edgeRow v c.1.1)
  else (threeArmsSupports c.1.1.2).image (vertexRow e d (vertex G c.1))

def mate (c : Column e) : Column e := (c.1, !c.2)

theorem perfect (c : Column e) : mate (mate c) = c ∧ mate c ≠ c := by
  rcases c with ⟨s,b⟩
  cases b <;> simp [mate]

def Budget (G : Ends v e) (d : ℕ) : Prop :=
  ∃ B, Valid (supports G d) B ∧ ∀ i : Slot e, (B (i,false)).card + (B (i,true)).card ≤ d+1

def Colourable (G : Ends v e) : Prop := ∃ c : Fin v → Colour, ∀ j, c (G j false) ≠ c (G j true)

def heavy (G : Ends v e) (c : Fin v → Colour) (p : Port e) : Bool :=
  decide (c (G p.1 false) = p.2)

def assignment (G : Ends v e) (d : ℕ) (c : Fin v → Colour) (i : Column e) :
    Finset (Row v e d) :=
  if i.2 then (auxLoss d (heavy G c i.1.1) i.1.2).image (edgeRow v i.1.1)
  else (armsLoss (c (vertex G i.1)) i.1.1.2).image (vertexRow e d (vertex G i.1))

lemma assignment_valid (G : Ends v e) (d : ℕ) (c : Fin v → Colour) :
    Valid (supports G d) (assignment G d c) := by
  constructor
  · rintro ⟨i, b⟩
    cases b
    · exact disj_map (vertex_inj e d _) ((arms_ok _).1 _)
    · exact disj_map (edge_inj v d _) ((aux_valid d _).1 _)
  · rintro ⟨⟨p,s⟩, b⟩ ⟨⟨q,t⟩, a⟩
    cases b <;> cases a <;> simp only [supports, assignment, Bool.false_eq_true, ↓reduceIte]
    · by_cases he : vertex G (p,s) = vertex G (q,t)
      · rw [he]
        exact pair_map (vertex_inj e d _) ((arms_ok _).2 _ _)
      · apply far_pair
        intro x y h
        exact he (congrArg Prod.fst (Sum.inl.inj h))
    · apply far_pair; intro _ _ h; exact nomatch h
    · apply far_pair; intro _ _ h; exact nomatch h
    · by_cases he : p = q
      · subst q
        exact pair_map (edge_inj v d p) ((aux_valid d _).2 _ _)
      · apply far_pair
        intro x y h
        exact he (congrArg Prod.fst (Sum.inr.inj h))

theorem forward (G : Ends v e) (hd : 1 ≤ d) (h : Colourable G) : Budget G d := by
  obtain ⟨c, hc⟩ := h
  refine ⟨_, assignment_valid G d c, ?_⟩
  rintro ⟨⟨j,a⟩,s⟩
  have ok : heavy G c (j,a) = s → c (G j s) ≠ a := by
    cases s
    · simp [heavy]
    · intro he ha
      have he' : c (G j false) = a := of_decide_eq_true he
      exact hc j (he'.trans ha.symm)
  simp only [assignment, Bool.false_eq_true, ↓reduceIte]
  rw [Finset.card_image_of_injective _ (vertex_inj e d _),
      Finset.card_image_of_injective _ (edge_inj v d _), arms_count]
  change (if c (G j s) = a then 2 else 1) + (auxLoss d (heavy G c (j,a)) s).card ≤ d+1
  by_cases he : heavy G c (j,a) = s
  · simp only [ok he, auxLoss, he, ↓reduceIte, wing_size]
    omega
  · simp only [auxLoss, he, ↓reduceIte, Finset.card_empty]
    split <;> omega

def endpoint (G : Ends v e) (z : Inc e) := G z.1 z.2
def copyCol (z : Inc e) (a : Colour) : Column e := (((z.1,a),z.2),false)

/-- Exchanging one arm between copies preserves the index of the large
loss. Two unchanged coordinates suffice to identify the colour. -/
lemma exchange : ∀ a c c' : Colour, (∀ i, i ≠ a → armsLoss c i = armsLoss c' i) → c = c' :=
  by decide

lemma consistent {G : Ends v e} {B : Column e → Finset (Row v e d)}
    (h : Valid (supports G d) B) :
    ∃ c : Fin v → Colour, ∀ z : Inc e, 2 ≤ (B (copyCol z (c (endpoint G z)))).card := by
  classical
  have one : ∀ u : Fin v, ∃ a : Colour, ∀ z : Inc e, endpoint G z = u →
      2 ≤ (B (copyCol z a)).card := by
    intro u
    by_cases hx : ∃ z, endpoint G z = u
    · obtain ⟨z₀, hz₀⟩ := hx
      have localCopy : ∀ g : Colour → Inc e, (∀ i, endpoint G (g i) = u) →
          ∃ c, ∀ i, pull (vertexRow e d u) (B (copyCol (g i) i)) = armsLoss c i := by
        intro g hg
        apply local_colour h (vertex_inj e d u) (fun i => copyCol (g i) i)
        intro i
        change (threeArmsSupports i).image (vertexRow e d (endpoint G (g i))) = _
        rw [hg]
      obtain ⟨a,ha⟩ := localCopy (fun _ => z₀) (fun _ => hz₀)
      refine ⟨a, ?_⟩
      intro z hz
      let g := fun i => if i = a then z else z₀
      obtain ⟨a',ha'⟩ := localCopy g (by intro i; unfold g; split <;> assumption)
      have he : a = a' := exchange a a a' (by
        intro i hi
        rw [← ha i, ← ha' i]
        simp [g, hi])
      subst a'
      have eq := ha' a
      simp only [g, ↓reduceIte] at eq
      have le := pull_size (vertex_inj e d u) (B (copyCol z a))
      simp only [eq, arms_count, ↓reduceIte] at le
      exact le
    · exact ⟨0, fun z h' => (hx ⟨z,h'⟩).elim⟩
  exact ⟨fun u => Classical.choose (one u),
    fun z => Classical.choose_spec (one (endpoint G z)) z rfl⟩

theorem reverse (G : Ends v e) (h : Budget G d) : Colourable G := by
  obtain ⟨B, hw, hb⟩ := h
  obtain ⟨c,hc⟩ := consistent hw
  refine ⟨c, ?_⟩
  intro j he
  let p : Port e := (j, c (G j false))
  let g : Bool → Column e := fun s => ((p,s),true)
  have hr := hw.pullback (edgeRow (d := d) v p) g
  have eq : (fun s => pull (edgeRow (d := d) v p) (supports G d (g s))) = half d := by
    funext s
    exact pull_image (edge_inj v d p) (half d s)
  rw [eq] at hr
  obtain ⟨s,hs⟩ := aux_heavy hr
  have le : d ≤ (B ((p,s),true)).card :=
    hs.trans (pull_size (edge_inj v d p) (B (g s)))
  have big : 2 ≤ (B ((p,s),false)).card := by
    have ha : c (endpoint G (j,s)) = c (G j false) := by
      cases s
      · rfl
      · exact he.symm
    have h' := hc (j,s)
    rw [ha] at h'
    exact h'
  have cost := hb (p,s)
  omega

theorem reduction (G : Ends v e) (b : ℕ) (hb : 2 ≤ b) :
    Colourable G ↔ Budget G (b-1) :=
  ⟨forward G (by omega), reverse G⟩

theorem dimensions (v e d : ℕ) :
    Fintype.card (Row v e d) = v * 4 + (e * 3) * (2 * d + 1) ∧
    Fintype.card (Column e) = e * 3 * 2 * 2 := by
  simp [Row, Column, Slot, Port, Colour, Aux, Fintype.card_sum, Fintype.card_option]

theorem binary_supports (G : Ends v e) (i : Column e) : (supports G 1 i).card = 2 := by
  rcases i with ⟨⟨⟨j,a⟩,s⟩,b⟩
  cases b
  · change ((threeArmsSupports a).image (vertexRow e 1 (G j s))).card = 2
    rw [Finset.card_image_of_injective _ (vertex_inj e 1 _)]
    fin_cases a <;> decide
  · change ((half 1 s).image (edgeRow (d := 1) v (j,a))).card = 2
    rw [Finset.card_image_of_injective _ (edge_inj v 1 _)]
    cases s <;> decide

def DegreeFour (G : Ends v e) : Prop :=
  ∀ u, (Finset.univ.filter (fun z : Inc e => endpoint G z = u)).card ≤ 4

/-- One or two equality/constant-size arm tests per cell. No search
through the graph or through the row blocks is needed. -/
def tests (G : Ends v e) (r : Row v e d) (c : Column e) : List Bool :=
  match r, c.2 with
  | .inl (u,x), false =>
    [decide (u = vertex G c.1), decide (x ∈ threeArmsSupports c.1.1.2)]
  | .inr (p,none), true => [decide (p = c.1.1)]
  | .inr (p,some (s,_)), true => [decide (p = c.1.1),decide (s = c.1.2)]
  | _, _ => [false]

def writeCell (G : Ends v e) (r : Row v e d) (c : Column e) : Bool × ℕ :=
  (tests G r c).foldl (fun acc b => (acc.1 && b, acc.2 + 1)) (true,0)

theorem cell_spec (G : Ends v e) (r : Row v e d) (c : Column e) :
    ((writeCell G r c).1 = true ↔ r ∈ supports G d c) ∧ (writeCell G r c).2 ≤ 2 := by
  rcases c with ⟨⟨p,s⟩,b⟩
  cases r with
  | inl z =>
    obtain ⟨u,x⟩ := z
    cases b
    · simp only [writeCell, tests, supports, vertexRow, List.foldl, Bool.true_and,
        Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, Finset.mem_image,
        Sum.inl.injEq, Prod.mk.injEq]
      exact ⟨⟨fun ⟨hu, hx⟩ => ⟨x, hx, hu.symm, rfl⟩, fun ⟨y, hy, hu, hx⟩ => ⟨hu.symm, hx ▸ hy⟩⟩, by omega⟩
    · simp only [writeCell, tests, supports, edgeRow, List.foldl, Bool.true_and,
        ↓reduceIte, Finset.mem_image, reduceCtorEq, and_false, exists_false, Bool.false_eq_true]
      exact ⟨trivial, by omega⟩
  | inr z =>
    obtain ⟨q,y⟩ := z
    cases y with
    | none =>
      cases b
      · simp only [writeCell, tests, supports, vertexRow, List.foldl, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, Finset.mem_image, reduceCtorEq, and_false, exists_false]
        exact ⟨trivial, by omega⟩
      · simp only [writeCell, tests, supports, half, wing, edgeRow, List.foldl, Bool.true_and,
          decide_eq_true_eq, ↓reduceIte, Finset.mem_image, Finset.mem_insert, Sum.inr.injEq,
          Prod.mk.injEq]
        exact ⟨⟨fun h => ⟨none, Or.inl rfl, h.symm, rfl⟩,
          fun ⟨_, _, hq, _⟩ => hq.symm⟩, by omega⟩
    | some a =>
      obtain ⟨t,j⟩ := a
      cases b
      · simp only [writeCell, tests, supports, vertexRow, List.foldl, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, Finset.mem_image, reduceCtorEq, and_false, exists_false]
        exact ⟨trivial, by omega⟩
      · simp only [writeCell, tests, supports, half, wing, edgeRow, List.foldl, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte, Finset.mem_image, Finset.mem_insert,
          Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq]
        exact ⟨⟨fun ⟨hq, ht⟩ => ⟨some (t, j), Or.inr ⟨j, by rw [ht]⟩, hq.symm, rfl⟩,
          fun ⟨w, hw, hq, hw'⟩ => by
            rcases hw with rfl | ⟨j', rfl⟩
            · exact nomatch hw'
            · exact ⟨hq.symm, (Prod.mk.inj (Option.some.inj hw')).1.symm⟩⟩, by omega⟩

theorem dense_work (G : Ends v e) (d : ℕ) :
    (∑ r : Row v e d, ∑ c : Column e, ((writeCell G r c).2 + 1)) +
      Fintype.card (Column e) ≤
      (v*4 + e*3*(2*d+1)) * ((e*3*2*2)*3) + e*3*2*2 := by
  have hle : (∑ r : Row v e d, ∑ c : Column e, ((writeCell G r c).2 + 1)) ≤
      ∑ _r : Row v e d, ∑ _c : Column e, (3 : ℕ) :=
    Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ =>
      Nat.succ_le_succ (cell_spec G r c).2
  obtain ⟨hr,hc⟩ := dimensions v e d
  have he : (∑ _r : Row v e d, ∑ _c : Column e, (3 : ℕ)) =
      (v*4 + e*3*(2*d+1)) * ((e*3*2*2)*3) := by
    simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,hr,hc]
  rw [he] at hle
  exact Nat.add_le_add hle (le_of_eq hc)

lemma repeated_vertex (G : Ends v e) (d : ℕ) (p q : Slot e) (b : Bool)
    (he : supports G d (p,false) = supports G d (q,b)) :
    b = false ∧ vertex G p = vertex G q ∧ p.1.2 = q.1.2 := by
  have hm : vertexRow e d (vertex G p) 0 ∈ supports G d (p,false) := by
    have h0 : ∀ a, 0 ∈ threeArmsSupports a := by decide
    exact Finset.mem_image.mpr ⟨0,h0 _,rfl⟩
  rw [he] at hm
  cases b
  · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (show vertexRow e d (vertex G p) 0 ∈
        (threeArmsSupports q.1.2).image (vertexRow e d (vertex G q)) from hm)
    have hu : vertex G p = vertex G q := (congrArg Prod.fst (Sum.inl.inj hx)).symm
    change (threeArmsSupports p.1.2).image (vertexRow e d (vertex G p)) =
      (threeArmsSupports q.1.2).image (vertexRow e d (vertex G q)) at he
    rw [hu] at he
    have ha := congrArg (pull (vertexRow e d (vertex G q))) he
    rw [pull_image (vertex_inj _ _ _),pull_image (vertex_inj _ _ _)] at ha
    exact ⟨rfl,hu,(show ∀ a b, threeArmsSupports a = threeArmsSupports b → a = b by decide) _ _ ha⟩
  · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (show vertexRow e d (vertex G p) 0 ∈
        (half d q.2).image (edgeRow v q.1) from hm)
    exact nomatch hx

theorem multiplicity (G : Ends v e) (hd : DegreeFour G) (d : ℕ) (c : Column e) :
    (Finset.univ.filter (fun a => supports G d a = supports G d c)).card ≤ 4 := by
  rcases c with ⟨p,b⟩
  cases b
  · let I := Finset.univ.filter (fun z : Inc e => endpoint G z = vertex G p)
    refine le_trans (Finset.card_le_card (t := I.image (fun z => copyCol z p.1.2)) ?_)
      (Finset.card_image_le.trans (hd (vertex G p)))
    rintro ⟨⟨⟨j,a⟩,s⟩,t⟩ hx
    obtain ⟨ht,hu,ha⟩ := repeated_vertex G d p ((j,a),s) t (Finset.mem_filter.mp hx).2.symm
    refine Finset.mem_image.mpr ⟨(j,s),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.symm⟩,?_⟩
    change p.1.2 = a at ha
    simp only [copyCol,ht,ha]
  · let f := fun s : Bool => ((p.1,s),true)
    refine le_trans (Finset.card_le_card (t := Finset.univ.image f) ?_)
      (Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_bool]; decide))
    rintro ⟨⟨q,s⟩,t⟩ hx
    have he := (Finset.mem_filter.mp hx).2
    cases t
    · exact Bool.noConfusion (repeated_vertex G d (q,s) p true he).1
    · have hm : edgeRow (d := d) v q none ∈ supports G d ((q,s),true) :=
        Finset.mem_image.mpr ⟨none, Finset.mem_insert_self _ _, rfl⟩
      rw [he] at hm
      obtain ⟨x,_,h⟩ := Finset.mem_image.mp (show edgeRow (d := d) v q none ∈
        (half d p.2).image (edgeRow v p.1) from hm)
      have hq : p.1 = q := congrArg Prod.fst (Sum.inr.inj h)
      subst q
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩

end PersistentPhylogeny.Matching
