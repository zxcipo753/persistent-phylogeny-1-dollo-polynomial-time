module

public import PersistentPhylogeny.ForestOwners

@[expose] public section

namespace PersistentPhylogeny.ForestOwners

open Hereditary Hierarchy ChildRanks SparseGraph RankTable

variable {n : ℕ}

def query (t : Forest n) (A : List Label) :=
  let p := owners t
  let u := search p.1 A
  (u.1,p.2+2*n+u.2+2)

def ExactAt (t : Forest n) (A : List Label) (v : Option ℕ) : Prop :=
  let f := (owners t).1
  let R := (sweep f n).marked
  let b := projectChildren f A
  Bounded b.2.1 b.1 ∧ Result b.2.1 v b.1 ∧
    ∀ y ∈ rows t, ∃ i, cell f i ∈ tops t ∧ f y.val = some i ∧
      ∃ x < n, f x = some i ∧ R x = true ∧
        ∀ a ∈ A, Multiple f a → Fit (supportOf n a) t →
          ((∃ z ∈ b.1, mapped (make R n).1 a = some z ∧ z.id = a.id ∧ z.has (before R x)) ↔
            a.has y.val)

theorem forest_search (t : Forest n) (h : Valid t) (A : List Label) (ha : Bounded n A) :
    (query t A).2 ≤ 1220+2405*n+20*weight t+2377*A.length ∧ ExactAt t A (query t A).1 := by
  let f := (owners t).1
  obtain ⟨hw,_,hc,hn⟩ := forest_owners t h
  obtain ⟨hs,hb,hr⟩ := child_search f A ha
  obtain ⟨_,_,_,_,_,_,hp⟩ := child_labels f A ha
  refine ⟨?_,hb,hr,?_⟩
  · change (owners t).2+2*n+(search f A).2+2 ≤ _
    omega
  · intro y hy
    obtain ⟨i,hi,_,ht⟩ := hc y hy
    obtain ⟨x,hx,he,hm,hq⟩ := hp i ⟨y.val,y.isLt,hi⟩
    refine ⟨i,ht,hi,x,hx,he,hm,?_⟩
    intro a hmem hmul hfit
    refine hq a hmem hmul ?_ y hi
    intro j cross
    have hne : (cell f j).Nonempty := cross.1.mono Finset.inter_subset_left
    exact hfit _ (hn j hne) ((crosses_comm _ _).mp cross)

/-- Failure during installation stops before the graph is allocated.
A successful run uses the exact forest returned by the last update. -/
def installAndSearch (xs : List (Rows n)) (A : List Label) : Option (Option ℕ) × ℕ :=
  let r := build xs
  match r.1 with
  | none => (none,r.2+2)
  | some t =>
    let q := query t A
    (some q.1,r.2+q.2+4)

theorem install_search (xs : List (Rows n)) (hx : ∀ a ∈ xs, a.Nonempty)
    (A : List Label) (ha : Bounded n A) :
    let u := installAndSearch xs A
    u.2 ≤ 1226+2451*n+xs.length*(10+69*n)+2377*A.length ∧
    (u.1.isSome ↔ Laminar xs.toFinset) ∧
    ∀ v, u.1 = some v → ∃ t, (build xs).1 = some t ∧
      nodes t = Finset.univ.image atom ∪ xs.toFinset ∧ ExactAt t A v := by
  obtain ⟨hw,he,ht⟩ := hierarchy_schedule xs hx
  unfold installAndSearch
  dsimp only
  cases e : (build xs).1 with
  | none =>
    rw [e] at he
    exact ⟨show (build xs).2+2 ≤ _ by omega,he,by simp⟩
  | some t =>
    obtain ⟨h,_,hn,hl⟩ := ht t e
    obtain ⟨hc,hr⟩ := forest_search t h A ha
    rw [e] at he
    refine ⟨show (build xs).2+(query t A).2+4 ≤ _ by omega,?_,?_⟩
    · exact (iff_of_true rfl (he.mp rfl))
    · intro v hv
      change some (query t A).1 = some v at hv
      have eq := Option.some.inj hv
      exact ⟨t,rfl,hn,eq ▸ hr⟩

end PersistentPhylogeny.ForestOwners
