module

public import PersistentPhylogeny.Uniform

@[expose] public section

/-! Execution after synthesis. Instrument the wire format instead of
assigning a budget to a decision-tree leaf. The cost here covers the
oracle interface and serializing the resulting tree. -/
namespace PersistentPhylogeny.Transport

open Hereditary Decision

variable {n m : ℕ} {A : Fin m → Bool}

inductive Record (n m : ℕ) where
  | bit : Fin n → Bool → Record n m
  | call : Fin m → Bool → Record n m
  | status : Bool → Record n m
  | root : Fin m → Bool → Record n m
  | edge : ℕ → Fin m → Bool → Record n m
  | placement : Fin n → ℕ → Record n m

def prepare (D : Rows n) : List (Fin n × Bool) :=
  (List.finRange n).map (fun i => (i,decide (i ∈ D)))

def receive (xs : List (Fin n × Bool)) : Rows n :=
  ((xs.filter Prod.snd).map Prod.fst).toFinset

lemma roundtrip (D : Rows n) : receive (prepare D) = D := by
  ext r
  rw [receive,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨i,b⟩,hi,rfl⟩
    obtain ⟨h,hb⟩ := List.mem_filter.mp hi
    obtain ⟨x,_,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact of_decide_eq_true hb
  · intro h
    exact ⟨(r,decide (r ∈ D)),List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨r,List.mem_finRange _,rfl⟩,decide_eq_true h⟩,rfl⟩

def output : Option (CompactTree n m A) → List (Record n m)
  | none => [.status false]
  | some T =>
    .status true ::
    (((List.finRange m).map (fun i => Record.root (n := n) i (A i))) ++
     ((List.finRange T.numEdges).map (fun e =>
       Record.edge (n := n) (T.parent e).val (T.event e).char (T.event e).isGain)) ++
     ((List.finRange n).map (fun r => Record.placement (m := m) r (T.rowVertex r).val)))

def transmit (L : Rule (Fin m) n) :
    Decision (Query m n) (Option (CompactTree n m A)) →
    List (Record n m) × Option (CompactTree n m A)
  | .stop y => (output y,y)
  | .ask x f =>
    let xs := prepare x.2
    let b := L x.1 (receive xs)
    let r := transmit L (f b)
    ((xs.map (fun p => Record.bit (m := m) p.1 p.2)) ++ Record.call (n := n) x.1 b :: r.1, r.2)

theorem traffic (L : Rule (Fin m) n) (t : Decision (Query m n) (Option (CompactTree n m A))) :
    (transmit L t).2 = (run (Function.uncurry L) t).2 ∧
    (transmit L t).1.length = (run (Function.uncurry L) t).1.length * (n+1) +
      (output (run (Function.uncurry L) t).2).length := by
  induction t with
  | stop => simp [transmit,run]
  | ask x f ih =>
    have h := ih (L x.1 x.2)
    have hp : (prepare x.2).length = n := by simp [prepare]
    simp only [transmit,roundtrip,run,Function.uncurry,List.length_append,List.length_map,hp,
      List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨h.1,by omega⟩

theorem wire_bound (A : Fin m → Bool) (M : Fin n → Fin m → Bool)
    (L : Rule (Fin m) n) (hd : Downward (inactive A) L) (hn : 0 < n) (hm : 0 < m) :
    let r := transmit L (Uniform.algorithm A M)
    r.1.length ≤ 13*n*m ∧ (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → Output M L T := by
  obtain ⟨hc,_,he,ho⟩ := Uniform.uniform_reconstruction A M L hd
  obtain ⟨hy,ht⟩ := traffic L (Uniform.algorithm A M)
  dsimp only
  rw [hy,ht]
  refine ⟨?_,he,ho⟩
  have hout : (output (run (Function.uncurry L) (Uniform.algorithm A M)).2).length ≤
      1 + 3*m + n := by
    cases h : (run (Function.uncurry L) (Uniform.algorithm A M)).2 with
    | none => simp [output]; omega
    | some T =>
      have hb := (ho T h).1
      simp only [output,List.length_cons,List.length_append,List.length_map,List.length_finRange]
      omega
  have h₁ : n ≤ n*m := Nat.le_mul_of_pos_right _ hm
  have h₂ : m ≤ n*m := Nat.le_mul_of_pos_left _ hn
  have h₃ := Nat.mul_le_mul_right (n+1) hc
  calc
    _ ≤ 4*m*(n+1)+(1+3*m+n) := Nat.add_le_add h₃ hout
    _ = 4*(n*m) + 7*m + 1 + n := by ring
    _ ≤ 13*(n*m) := by omega
    _ = 13*n*m := by ring

end PersistentPhylogeny.Transport
