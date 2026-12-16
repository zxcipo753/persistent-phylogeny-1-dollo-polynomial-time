module

public import PersistentPhylogeny.AddressLists

@[expose] public section

/-! The source alphabet consists of a vertex list and two endpoint
registers per edge. Degree counts incidences, so it agrees with ordinary
degree on the simple graphs of the source problem. The map reads only
the endpoints and the dimensions. The degree proof is erased. -/
namespace PersistentPhylogeny.Karp

open Matching BitReduction BitVerifier AddressLists

structure Input where
  v : ℕ
  e : ℕ
  ends : Ends v e
  degree : DegreeFour ends

def Graph3Colorable (x : Input) : Prop :=
  ∃ f : Fin x.v → Fin 3, ∀ j : Fin x.e, f (x.ends j false) ≠ f (x.ends j true)

def length (x : Input) := x.v+x.e+1

/-- The four buffers are the two directories followed by the addressed
bits of the rectangular and square tables. Count every record, even
when its bit is zero. -/
abbrev Buffers (v e d : ℕ) := List (Row v e d) × List (Column e) ×
  List ((Column e × Row v e d) × Bool) × List ((Column e × Column e) × Bool)

variable {v e d : ℕ}

def volume (y : Buffers v e d) :=
  y.1.length+y.2.1.length+y.2.2.1.length+y.2.2.2.length

def bits (y : Buffers v e d) : Matrix (Row v e d) (Column e) :=
  fun i r => atBit y.2.2.1 (i,r)

def edges (y : Buffers v e d) : Adj (Column e) :=
  fun i j => atBit y.2.2.2 (i,j)

def SharedPairwise (b : ℕ) (y : Buffers v e d) :=
  problem b (Row v e d) (Column e) y.1 (bits y) (edges y)

def MatchingFormat (b : ℕ) (y : Buffers v e d) : Prop :=
  Certificates.Enum y.1 ∧ Certificates.Enum y.2.1 ∧
  y.2.2.1.length = y.2.1.length*y.1.length ∧
  y.2.2.2.length = y.2.1.length*y.2.1.length ∧
  (∀ c z, edges y c z = true ↔ z = mate c) ∧
  (∀ c, mate (mate (e := e) c) = c ∧ mate c ≠ c) ∧
  (∀ c, (Finset.univ.filter (fun a => decode y.1 (bits y) a =
    decode y.1 (bits y) c)).card ≤ 4) ∧
  (b = 2 → ∀ c, (decode y.1 (bits y) c).card = 2)

def reduce (b : ℕ) (x : Input) : Buffers x.v x.e (b-1) × ℕ :=
  produce x.ends (b-1)

def quadratic (b : ℕ) (x : Input) :=
  (8192+4096*(b-1))*(length x)^2

set_option maxHeartbeats 800000 in
lemma volume_bound (G : Ends v e) (d : ℕ) :
    volume (produce G d).1 ≤ (8192+4096*d)*(v+e+1)^2 := by
  rw [produce_eq]
  obtain ⟨ha,hb,_⟩ := writer_work G d
  have hs := Encoding.sizes v e d
  simp only [volume,ha,hb,hs.1,hs.2,rowCount,colCount]
  let rest := 8192+16380*v+16369*e+8192*v^2+16336*v*e+8012*e^2+
    d*(4096+8192*v+8186*e+4096*v^2+8192*v*e+4024*e^2)
  refine (Nat.le_add_right _ rest).trans_eq ?_
  unfold rest
  ring

lemma format (x : Input) (b : ℕ) (hb : 2 ≤ b) :
    MatchingFormat b (reduce b x).1 ∧
    (Graph3Colorable x ↔ SharedPairwise b (reduce b x).1) := by
  obtain ⟨_,he,hg,hm,hc,hs,_⟩ := degree_four_karp b hb x.ends x.degree
  obtain ⟨ha,hz,_⟩ := writer_work x.ends (b-1)
  obtain ⟨hr,ht⟩ := Encoding.sizes x.v x.e (b-1)
  rw [reduce,produce_eq]
  exact ⟨⟨Encoding.rows_all _ _ _,Encoding.columns_all _,by
    dsimp only
    rw [hr,ht]
    exact ha,by
    dsimp only
    rw [ht]
    exact hz,hg,hm,hc,hs⟩,he⟩

/-- Unconditional many-one reduction on the degree-four source domain.
Writing b = t+2 ranges over every fixed threshold in the hard range.
The same writer and certificate interpreter serve every input size. -/
theorem graph_karp (t : ℕ) :
    InNP (problem (t+2)) ∧
    ∀ x : Input,
      let b := t+2
      let z := reduce b x
      MatchingFormat b z.1 ∧
      volume z.1 ≤ quadratic b x ∧ z.2 ≤ quadratic b x ∧
      (Graph3Colorable x → SharedPairwise b z.1) ∧
      (SharedPairwise b z.1 → Graph3Colorable x) ∧
      (Graph3Colorable x ↔ ∃ B, (run (code b) z.1.1 z.1.2.1
        (bits z.1) B (edges z.1)).1 = true) := by
  refine ⟨in_np _,?_⟩
  intro x
  have hb : 2 ≤ t+2 := by omega
  obtain ⟨hf,he⟩ := format x (t+2) hb
  obtain ⟨_,_,_,_,_,hv,_⟩ := counted_reduction (t+2) hb x.ends x.degree
  exact ⟨hf,volume_bound x.ends _,time_bound x.ends _,he.mp,he.mpr,hv⟩

end PersistentPhylogeny.Karp
