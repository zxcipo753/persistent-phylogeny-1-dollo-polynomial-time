module

public import PersistentPhylogeny.ChildRanks

@[expose] public section

namespace PersistentPhylogeny.ChildRanks

open SparseGraph Discovery EndpointBank

variable {n : ℕ}

def start (d : ℕ) : List Label → Option ℕ × ℕ
  | [] => (none,2)
  | a :: xs =>
    let t := Discovery.select d (a::xs) a
    (t.1,t.2+5)

def search (f : Owners n) (A : List Label) : Option ℕ × ℕ :=
  let b := projectChildren f A
  let t := start b.2.1 b.1
  (t.1,b.2.2+t.2+2)

def Result (d : ℕ) (v : Option ℕ) : List Label → Prop
  | [] => v = none
  | a :: xs =>
    let L := a::xs
    let ls := (explore d L a).labels
    Grows L (fun y => y = a.left.lo) ls ∧
    (∀ y, Path (SameLabel L) a.left.lo y → ∃ b ∈ ls, b.has y) ∧
    (match v with
     | none => ∀ i, 0 < i → i ≤ ls.length → 1 < gaps ls i 0 d
     | some j => j < ls.length ∧ gaps ls (j+1) 0 d ≤ 1 ∧
         ∀ i, 0 < i → i ≤ j → 1 < gaps ls i 0 d)

lemma start_spec (d : ℕ) (B : List Label) (hb : Bounded d B) :
    (start d B).2 ≤ 1203+2378*d+2351*B.length ∧ Result d (start d B).1 B := by
  cases B with
  | nil => exact ⟨show 2 ≤ _ by omega,rfl⟩
  | cons a xs =>
    obtain ⟨hw,hr⟩ := discovery_prefix d (a::xs) hb a List.mem_cons_self
    exact ⟨show (Discovery.select d (a::xs) a).2+5 ≤ _ by omega,hr⟩

/-- End-to-end for one child list, from row ownership and raw support
endpoints through the first prefix. The empty projected list is handled
without reading a starting vertex. -/
theorem child_search (f : Owners n) (A : List Label) (ha : Bounded n A) :
    let b := projectChildren f A
    let out := search f A
    out.2 ≤ 1217+2403*n+2377*A.length ∧
    Bounded b.2.1 b.1 ∧ Result b.2.1 out.1 b.1 := by
  obtain ⟨hw,hl,_,hd,hb,_⟩ := child_labels f A ha
  obtain ⟨hc,he⟩ := start_spec _ _ hb
  refine ⟨?_,hb,he⟩
  change (projectChildren f A).2.2+(start (projectChildren f A).2.1 (projectChildren f A).1).2+2 ≤ _
  omega

end PersistentPhylogeny.ChildRanks
