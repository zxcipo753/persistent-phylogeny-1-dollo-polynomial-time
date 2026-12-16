module

public import PersistentPhylogeny.HierarchyInsert

@[expose] public section

/-! A sequence of nonempty event proposals starts with isolated row
leaves. Repeated proposals reuse the same node. A failed insertion ends
the pass immediately and is included in the work bound. -/
namespace PersistentPhylogeny.Hierarchy

open Hereditary

variable {n : ℕ}

def leaves : List (Fin n) → Forest n × ℕ
  | [] => (.nil,1)
  | x :: xs =>
    let b := leaves xs
    (cat (.leaf x) b.1,b.2+6)

def atom (x : Fin n) : Rows n := {x}

lemma leaves_spec (xs : List (Fin n)) (h : xs.Nodup) :
    let t := (leaves xs).1
    Valid t ∧ rows t = xs.toFinset ∧ nodes t = xs.toFinset.image atom ∧
      weight t = xs.length ∧ (leaves xs).2 = 1+6*xs.length := by
  induction xs with
  | nil => simp [leaves,Valid,rows,weight,nodes]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    obtain ⟨v,r,e,w,c⟩ := ih ht
    obtain ⟨hr,hn,hw,hv⟩ := cat_spec (.leaf x) (leaves xs).1
    have d : Disjoint (rows (.leaf x)) (rows (leaves xs).1) := by
      simp [rows,r,hx]
    refine ⟨hv trivial v d,?_,?_,?_,?_⟩
    · change rows (cat (.leaf x) (leaves xs).1) = _
      rw [hr,r]
      ext y
      simp [rows]
    · change nodes (cat (.leaf x) (leaves xs).1) = _
      rw [hn,e,List.toFinset_cons,Finset.image_insert]
      ext y
      simp [nodes,atom]
    · change weight (cat (.leaf x) (leaves xs).1) = _
      rw [hw,weight,w,List.length_cons,Nat.add_comm]
    · change (leaves xs).2 + 6 = _
      rw [c,List.length_cons]
      omega

structure Ready (t : Forest n) : Prop where
  valid : Valid t
  full : rows t = Finset.univ
  lam : Laminar (nodes t)
  positive : ∀ x ∈ nodes t, x.Nonempty
  size : weight t ≤ (nodes t).card

lemma initial_ready (n : ℕ) :
    Ready (leaves (List.finRange n)).1 ∧
    nodes (leaves (List.finRange n)).1 = Finset.univ.image atom ∧
    (leaves (List.finRange n)).2 = 1+6*n := by
  obtain ⟨v,r,e,w,c⟩ := leaves_spec (List.finRange n) (List.nodup_finRange _)
  have hall : (List.finRange n).toFinset = Finset.univ := by ext x; simp
  rw [hall] at r e
  rw [List.length_finRange] at w c
  refine ⟨⟨v,r,?_,?_,?_⟩,e,c⟩
  · rw [e]
    intro x hx y _
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact not_crosses_singleton_left z y
  · rw [e]
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.singleton_nonempty _
  · have hi : Function.Injective (atom (n := n)) := by
      intro x y h
      have hm : x ∈ atom y := h ▸ (show x ∈ atom x from Finset.mem_singleton_self x)
      exact Finset.mem_singleton.mp hm
    rw [w,e,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

lemma limit {t : Forest n} (h : Ready t) : weight t ≤ 2*n-1 :=
  h.size.trans (card_laminar_fin_le _ h.lam h.positive)

lemma advance {M : Rows n} {t u : Forest n} (h : Ready t) (hm : M.Nonempty)
    (hu : (update M t).1 = some u) : Ready u ∧ nodes u = insert M (nodes t) := by
  obtain ⟨v,r,e,l,w,c⟩ := (hierarchy_update M t hm h.valid h.full h.lam).2.2 u hu
  refine ⟨⟨v,r,l,?_,?_⟩,e⟩
  · rw [e]
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hm
    · exact h.positive d hd
  · rw [e]
    by_cases hp : M ∈ nodes t
    · rw [Finset.insert_eq_of_mem hp]
      exact (c hp).trans h.size
    · rw [Finset.card_insert_of_notMem hp]
      exact w.trans (Nat.succ_le_succ h.size)

def install (t : Forest n) : List (Rows n) → Option (Forest n) × ℕ
  | [] => (some t,1)
  | a :: xs =>
    let r := update a t
    match r.1 with
    | none => (none,r.2+2)
    | some u =>
      let b := install u xs
      (b.1,r.2+2+b.2)

lemma install_spec (xs : List (Rows n)) (t : Forest n) (h : Ready t)
    (hx : ∀ a ∈ xs, a.Nonempty) :
    (install t xs).2 ≤ 1+xs.length*(10+69*n) ∧
    ((install t xs).1.isSome ↔ Laminar (nodes t ∪ xs.toFinset)) ∧
    ∀ u, (install t xs).1 = some u → Ready u ∧ nodes u = nodes t ∪ xs.toFinset := by
  induction xs generalizing t with
  | nil => simp [install,h,h.lam]
  | cons a xs ih =>
    have ha := hx a List.mem_cons_self
    obtain ⟨hw,he,_⟩ := hierarchy_update a t ha h.valid h.full h.lam
    have ht := limit h
    have hw' : (update a t).2 + 2 ≤ 10+69*n := by omega
    have extn : nodes t ∪ (a :: xs).toFinset = insert a (nodes t) ∪ xs.toFinset := by
      ext d
      simp only [Finset.mem_union,List.mem_toFinset,List.mem_cons,Finset.mem_insert]
      tauto
    rw [install,extn,List.length_cons,Nat.succ_mul]
    dsimp only
    cases hu : (update a t).1 with
    | none =>
      have hf : ¬ Laminar (insert a (nodes t) ∪ xs.toFinset) := by
        intro l
        have ok := he.mpr (fun d hd => l a
          (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) d
          (Finset.mem_union_left _ (Finset.mem_insert_of_mem hd)))
        rw [hu] at ok
        exact Bool.false_ne_true ok
      refine ⟨?_,iff_of_false Bool.false_ne_true hf,?_⟩
      · exact hw'.trans (by omega)
      · intro u e
        contradiction
    | some u =>
      obtain ⟨g,e⟩ := advance h ha hu
      obtain ⟨hc,hi,hg⟩ := ih u g (fun d hd => hx d (List.mem_cons_of_mem _ hd))
      rw [← e]
      exact ⟨show (update a t).2+2+(install u xs).2 ≤ _ by omega,hi,hg⟩

def build (xs : List (Rows n)) : Option (Forest n) × ℕ :=
  let start := leaves (List.finRange n)
  let run := install start.1 xs
  (run.1,start.2+run.2)

theorem hierarchy_schedule (xs : List (Rows n)) (hx : ∀ a ∈ xs, a.Nonempty) :
    (build xs).2 ≤ 2+6*n+xs.length*(10+69*n) ∧
    ((build xs).1.isSome ↔ Laminar xs.toFinset) ∧
    ∀ u, (build xs).1 = some u → Valid u ∧ rows u = Finset.univ ∧
      nodes u = Finset.univ.image atom ∪ xs.toFinset ∧ weight u ≤ 2*n-1 := by
  obtain ⟨h,e,c⟩ := initial_ready n
  obtain ⟨hw,he,hg⟩ := install_spec xs _ h hx
  unfold build
  dsimp only
  refine ⟨by omega,he.trans ?_,?_⟩
  · rw [laminar_union_iff]
    refine ⟨fun a => a.2.1,fun l => ⟨h.lam,l,?_⟩⟩
    rw [e]
    intro d hd a _
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hd
    exact not_crosses_singleton_left z a
  · intro u hu
    obtain ⟨v,hn⟩ := hg u hu
    rw [e] at hn
    exact ⟨v.valid,v.full,hn,limit v⟩

end PersistentPhylogeny.Hierarchy
