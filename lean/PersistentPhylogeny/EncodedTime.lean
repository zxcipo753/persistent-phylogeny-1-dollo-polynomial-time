module

public import PersistentPhylogeny.WordBudget
public import PersistentPhylogeny.BitReduction
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Polynomial bounds on the same table encoding on both sides of the
budget threshold. Dimensions are explicit, so n+m+1 is bounded by the
input length, including matrices with no entries. -/
namespace PersistentPhylogeny.EncodedTime

open WordMasks WordSAT WordBudget BitVerifier Matching BitReduction

/-- The denotation of an input bit bank can be used without first
constructing a set object. Every indexed load is the original bit. -/
lemma input_view {n m : ℕ} (S : Matrix (Fin n) (Fin m)) (i : Fin m) (x : Fin n) :
    load (decode (List.finRange n) S i) x = (S i x,1) := by
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  change decide (x ∈ decode (List.finRange n) S i) = true ↔ S i x = true
  rw [decide_eq_true_eq,read_decode _ (Encoding.enumFin n)]

def decideEncoded {n m : ℕ} (b : ℕ) (S : Matrix (Fin n) (Fin m)) (g : Adj (Fin m)) :=
  recognizeBits (decode (List.finRange n) S) g b

set_option maxHeartbeats 2000000 in
lemma sixth_degree (n m : ℕ) : polynomial n m ≤ 4096*(n+m+1)^6 := by
  let q := 4065 + 24154*m + 59741*m^2 + 79272*m^3 + 59550*m^4 + 19192*m^5 + 832*m^6 +
    24576*n + 122461*n*m + 244093*n*m^2 + 243454*n*m^3 + 121546*n*m^4 + 24300*n*m^5 +
    61440*n^2 + 245751*n^2*m + 368612*n^2*m^2 + 245741*n^2*m^3 + 61440*n^2*m^4 +
    81920*n^3 + 245760*n^3*m + 245753*n^3*m^2 + 81913*n^3*m^3 +
    61440*n^4 + 122880*n^4*m + 61440*n^4*m^2 + 24576*n^5 + 24576*n^5*m + 4096*n^6
  refine (Nat.le_add_right (polynomial n m) q).trans_eq ?_
  unfold polynomial capsCost passCost trialCost formulaCost checkCost stageCost
    locateCost compatCost scanCost crossCost capCost expandCost bitCost satCost layerCost tick area q
  ring

theorem deterministic_small {n m : ℕ} (b : ℕ) (hb : b ≤ 1) (S : Matrix (Fin n) (Fin m))
    (g : Adj (Fin m)) :
    (∀ i x, load (decode (List.finRange n) S i) x = (S i x,1)) ∧
    ((decideEncoded b S g).1 = true ↔ problem b (Fin n) (Fin m) (List.finRange n) S g) ∧
    (decideEncoded b S g).2 ≤ 4096*(n+m+1)^6 := by
  obtain ⟨h,c⟩ := word_small (decode (List.finRange n) S) g b hb
  exact ⟨input_view S,h,c.trans (sixth_degree n m)⟩

lemma quadratic_output (v e d : ℕ) :
    (1+colCount e * rowCount v e d * 17) + (1+colCount e * colCount e * 19) ≤
      (4096+1224*d)*(v+e+1)^2 := by
  let q := 4094+8192*v+8192*e+4096*v^2+7376*v*e+748*e^2+
    d*(1224+2448*v+2448*e+1224*v^2+2448*v*e)
  refine (Nat.le_add_right _ q).trans_eq ?_
  unfold colCount rowCount q
  ring

/-- The same verifier accepts the concrete writer's output exactly on
colourable graphs. This statement does not assume a solver for the
source problem or take a complexity-class assertion as a hypothesis. -/
theorem encoded_colouring {v e : ℕ} (b : ℕ) (hb : 2 ≤ b) (G : Ends v e)
    (hd : DegreeFour G) :
    let d := b-1
    let rs := Encoding.rows v e d
    let cs := Encoding.columns e
    InNP (problem b) ∧
    (Colourable G ↔ ∃ B, (run (code b) rs cs (outputMatrix G d) B (outputGraph G)).1 = true) ∧
    (writeMatrix G d).2+(writeGraph G).2 ≤ (4096+1224*d)*(v+e+1)^2 ∧
    ∀ B, (run (code b) rs cs (outputMatrix G d) B (outputGraph G)).2 ≤
      256*(rs.length+1)*(cs.length+1)*(cs.length+1) := by
  obtain ⟨hn,he,_,_,_,_,hw⟩ := degree_four_karp b hb G hd
  have hr := Encoding.rows_all v e (b-1)
  have hc := Encoding.columns_all e
  have cert := fun B => bit_certificate _ _ hr hc (outputMatrix G (b-1)) B (outputGraph G) b
  refine ⟨hn,he.trans ?_,hw.trans (quadratic_output _ _ _),?_⟩
  · constructor
    · rintro ⟨B,hB⟩
      refine ⟨encode B,(cert _).1.mpr ?_⟩
      rw [roundtrip _ hr]
      exact hB
    · rintro ⟨B,hB⟩
      exact ⟨_,(cert B).1.mp hB⟩
  · intro B
    rw [(cert B).2]
    exact verification_bound b _ _

end PersistentPhylogeny.EncodedTime
