module

public import PersistentPhylogeny.BitVerifier

@[expose] public section

/-! A many-one map on dense bit tables. An endpoint is an input word.
The data path for an output address consists solely of word comparisons,
a possible endpoint load and Boolean gates. The matrix and the adjacency
table are both written in full, including their zero entries. -/
namespace PersistentPhylogeny.BitReduction

open Matching Certificates Blocks Counterexamples BitVerifier

variable {v e d : ℕ}

inductive Wire (v e : ℕ) where
  | fixed (a : Bool)
  | eqWord (x y : ℕ)
  | eqBit (x y : Bool)
  | endpointIs (j : Fin e) (s : Bool) (u : Fin v)
  | both (p q : Wire v e)

def Wire.run (G : Ends v e) : Wire v e → Bool × ℕ
  | .fixed a => (a,1)
  | .eqWord x y => (decide (x = y),1)
  | .eqBit x y => (decide (x = y),1)
  | .endpointIs j s u => (decide (u = G j s),2)
  | .both p q =>
    let a := p.run G
    let b := q.run G
    (a.1 && b.1,a.2+b.2+1)

def samePort (p q : Port e) : Wire v e :=
  .both (.eqWord p.1.val q.1.val) (.eqWord p.2.val q.2.val)

def pixel (c : Column e) (r : Row v e d) : Wire v e :=
  match r, c.2 with
  | .inl (u,x), false =>
    .both (.endpointIs c.1.1.1 c.1.2 u) (.fixed (decide (x ∈ threeArmsSupports c.1.1.2)))
  | .inr (p,none), true => samePort p c.1.1
  | .inr (p,some (s,_)), true => .both (samePort p c.1.1) (.eqBit s c.1.2)
  | _, _ => .fixed false

def link (c z : Column e) : Wire v e :=
  .both (samePort z.1.1 c.1.1)
    (.both (.eqBit z.1.2 c.1.2) (.eqBit z.2 (!c.2)))

lemma port_eq (G : Ends v e) (p q : Port e) :
    ((samePort p q).run G).1 = decide (p = q) := by
  rw [Bool.eq_iff_iff]
  simp only [samePort,Wire.run,Bool.and_eq_true,decide_eq_true_eq,Prod.ext_iff,Fin.ext_iff]

lemma pixel_spec (G : Ends v e) (c : Column e) (r : Row v e d) :
    ((pixel c r).run G).1 = decide (r ∈ supports G d c) ∧ ((pixel c r).run G).2 ≤ 5 := by
  have h : ((pixel c r).run G).1 = (writeCell G r c).1 := by
    rcases c with ⟨⟨p,s⟩,b⟩
    rcases r with t | t
    · obtain ⟨u,x⟩ := t
      cases b
      · simp only [pixel,Wire.run,writeCell,tests,vertex,List.foldl,Bool.true_and]
        rfl
      · simp [pixel,Wire.run,writeCell,tests]
    · obtain ⟨q,h⟩ := t
      cases h with
      | none => cases b <;> simp [pixel,port_eq,writeCell,tests,Wire.run]
      | some z =>
        obtain ⟨t,j⟩ := z
        cases b <;> simp [pixel,port_eq,writeCell,tests,Wire.run]
  refine ⟨h.trans (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact (cell_spec G r c).1)),?_⟩
  rcases c with ⟨⟨p,s⟩,b⟩
  rcases r with t | t
  · obtain ⟨u,x⟩ := t
    cases b <;> simp [pixel,Wire.run]
  · obtain ⟨q,y⟩ := t
    cases y with
    | none => cases b <;> simp [pixel,samePort,Wire.run]
    | some z => obtain ⟨t,j⟩ := z; cases b <;> simp [pixel,samePort,Wire.run]

lemma link_spec (G : Ends v e) (c z : Column e) :
    ((link c z).run G).1 = links c z ∧ ((link c z).run G).2 = 7 := by
  refine ⟨?_,rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp only [link,Wire.run,port_eq,links,Bool.and_eq_true,decide_eq_true_eq,mate,Prod.ext_iff]
  tauto

variable {α ι : Type}

/-- Materialize the list of addressed bits. The loop reads a fixed-width
address, dispatches on its tags, writes the result, advances the cursor
and branches. The wire computation uses the endpoint table directly. -/
def emit (G : Ends v e) (p : α → Wire v e) : List α → List (α × Bool) × ℕ
  | [] => ([],1)
  | x :: xs =>
    let h := (p x).run G
    let z := emit G p xs
    ((x,h.1)::z.1,z.2+(h.2+12))

lemma emit_spec (G : Ends v e) (p : α → Wire v e) (k : ℕ)
    (h : ∀ x, ((p x).run G).2 ≤ k) (xs : List α) :
    (emit G p xs).1 = xs.map (fun x => (x,((p x).run G).1)) ∧
    (emit G p xs).2 ≤ 1+xs.length*(k+12) := by
  induction xs with
  | nil => simp [emit]
  | cons x xs ih =>
    refine ⟨by simp only [emit,ih.1,List.map_cons],?_⟩
    simp only [emit,List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    have hx := h x
    omega

def atBit [DecidableEq α] (records : List (α × Bool)) (x : α) :=
  records.any (fun r => decide (r.1 = x) && r.2)

lemma read_emit [DecidableEq α] (G : Ends v e) (p : α → Wire v e)
    (xs : List α) (ha : Enum xs) (x : α) :
    atBit (emit G p xs).1 x = ((p x).run G).1 := by
  have he : (emit G p xs).1 = xs.map (fun y => (y,((p y).run G).1)) := by
    clear ha
    induction xs with
    | nil => rfl
    | cons y ys ih => simp only [emit,ih,List.map_cons]
  rw [he,Bool.eq_iff_iff,atBit,List.any_eq_true]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
    have eq : y = x := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
    subst y
    exact ((Bool.and_eq_true _ _).mp h).2
  · exact fun h => ⟨_,List.mem_map.mpr ⟨x,ha.2 x,rfl⟩,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true rfl,h⟩⟩

def writeMatrix (G : Ends v e) (d : ℕ) :=
  emit G (fun p : Column e × Row v e d => pixel p.1 p.2) (Encoding.columns e ×ˢ Encoding.rows v e d)

def writeGraph (G : Ends v e) :=
  emit G (fun p : Column e × Column e => link p.1 p.2) (Encoding.columns e ×ˢ Encoding.columns e)

def outputMatrix (G : Ends v e) (d : ℕ) : Matrix (Row v e d) (Column e) :=
  fun i r => atBit (writeMatrix G d).1 (i,r)

def outputGraph (G : Ends v e) : Adj (Column e) :=
  fun i j => atBit (writeGraph G).1 (i,j)

lemma output_eq (G : Ends v e) (d : ℕ) :
    outputMatrix G d = BitVerifier.encode (supports G d) ∧ outputGraph G = links := by
  have hc := Encoding.columns_all e
  have hr := Encoding.rows_all v e d
  constructor
  · funext i r
    exact (read_emit G (fun p : Column e × Row v e d => pixel p.1 p.2) _ (Encoding.enumProd hc hr) (i,r)).trans
      (pixel_spec G i r).1
  · funext i j
    exact (read_emit G (fun p : Column e × Column e => link p.1 p.2) _ (Encoding.enumProd hc hc) (i,j)).trans
      (link_spec G i j).1

def rowCount (v e d : ℕ) := v*4+(e*3)*(2*d+1)
def colCount (e : ℕ) := e*3*2*2

theorem writer_work (G : Ends v e) (d : ℕ) :
    (writeMatrix G d).1.length = colCount e * rowCount v e d ∧
    (writeGraph G).1.length = colCount e * colCount e ∧
    (writeMatrix G d).2 + (writeGraph G).2 ≤
      (1+colCount e * rowCount v e d * 17) + (1+colCount e * colCount e * 19) := by
  have hm := emit_spec G (fun p : Column e × Row v e d => pixel p.1 p.2) 5
    (fun p => (pixel_spec G p.1 p.2).2) (Encoding.columns e ×ˢ Encoding.rows v e d)
  have hg := emit_spec G (fun p : Column e × Column e => link p.1 p.2) 7
    (fun p => (link_spec G p.1 p.2).2.le) (Encoding.columns e ×ˢ Encoding.columns e)
  have hn : (Encoding.columns e ×ˢ Encoding.rows v e d).length = colCount e * rowCount v e d :=
    by rw [Encoding.length_enum (Encoding.enumProd (Encoding.columns_all _) (Encoding.rows_all _ _ _)),
           Fintype.card_prod,(dimensions v e d).1,(dimensions v e d).2]; rfl
  have hc : (Encoding.columns e ×ˢ Encoding.columns e).length = colCount e * colCount e :=
    by rw [Encoding.length_enum (Encoding.enumProd (Encoding.columns_all _) (Encoding.columns_all _)),
           Fintype.card_prod,(dimensions v e d).2]; rfl
  unfold writeMatrix writeGraph
  refine ⟨by rw [hm.1,List.length_map,hn],by rw [hg.1,List.length_map,hc],?_⟩
  have h := Nat.add_le_add hm.2 hg.2
  rw [hn,hc] at h
  exact h

/-- The target here is precisely the language checked by the bit verifier.
The hypotheses restrict the source domain and fix the threshold. -/
theorem degree_four_karp (b : ℕ) (hb : 2 ≤ b) (G : Ends v e) (hd : DegreeFour G) :
    InNP (problem b) ∧
    (Colourable G ↔ problem b (Row v e (b-1)) (Column e) (Encoding.rows v e (b-1))
      (outputMatrix G (b-1)) (outputGraph G)) ∧
    (∀ c z, outputGraph G c z = true ↔ z = mate c) ∧
    (∀ c, mate (mate (e := e) c) = c ∧ mate c ≠ c) ∧
    (∀ c, (Finset.univ.filter (fun a =>
      decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) a =
      decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) c)).card ≤ 4) ∧
    (b = 2 → ∀ c, (decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) c).card = 2) ∧
    (writeMatrix G (b-1)).2 + (writeGraph G).2 ≤
      (1+colCount e * rowCount v e (b-1) * 17) + (1+colCount e * colCount e * 19) := by
  classical
  obtain ⟨hm,hg⟩ := output_eq G (b-1)
  rw [hm,hg]
  have hr := Encoding.rows_all v e (b-1)
  have hc := Encoding.columns_all e
  refine ⟨in_np b,?_,fun _ _ => by simp [links],perfect,?_,?_,(writer_work G _).2.2⟩
  · unfold problem
    rw [roundtrip _ hr]
    have h := (matching_certificate G b hb _ _ hr hc).1
    refine h.trans (exists_congr (fun B => ?_))
    exact (verify_spec hr _ hc.2 _ _ _ _).1
  · rw [roundtrip _ hr]
    exact multiplicity G hd (b-1)
  · intro he
    rw [roundtrip _ hr]
    subst b
    exact binary_supports G

end PersistentPhylogeny.BitReduction
