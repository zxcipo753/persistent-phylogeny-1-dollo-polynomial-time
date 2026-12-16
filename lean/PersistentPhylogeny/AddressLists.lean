module

public import PersistentPhylogeny.EncodedTime

@[expose] public section

/-! Explicit list construction for the reduction. The source encoding
lists all vertices and edges, including isolated vertices. The colour,
arm and auxiliary ranges are fixed for a fixed threshold. The only
maps used below are fixed-width record constructors. -/
namespace PersistentPhylogeny.AddressLists

open Matching Encoding BitReduction BitVerifier

abbrev CodeList (α : Type) := List α × ℕ

variable {α β : Type}

/-- Prepend records to an existing buffer. The 16 slots allow reads and
writes of the fields of a row/column pair, its tags and the loop control. -/
def prepend (f : α → β) (tail : List β) : List α → CodeList β
  | [] => (tail,2)
  | x :: xs =>
    let a := prepend f tail xs
    (f x :: a.1,a.2+16)

lemma prepend_eq (f : α → β) (tail : List β) (xs : List α) :
    prepend f tail xs = (xs.map f ++ tail,2+16*xs.length) := by
  induction xs with
  | nil => simp [prepend]
  | cons x xs ih => simp [prepend,ih,Nat.mul_succ,Nat.add_assoc]

def cross (ys : List β) : List α → CodeList (α × β)
  | [] => ([],2)
  | x :: xs =>
    let z := cross ys xs
    let a := prepend (Prod.mk x) z.1 ys
    (a.1,z.2+a.2+5)

def crossCost (s t : ℕ) := 2+s*(7+16*t)

lemma cross_eq (ys : List β) (xs : List α) :
    cross ys xs = (xs ×ˢ ys,crossCost xs.length ys.length) := by
  induction xs with
  | nil => simp [cross,crossCost]
  | cons x xs ih =>
    rw [cross,ih,prepend_eq]
    refine Prod.ext ?_ ?_
    · rfl
    · simp only [crossCost,List.length_cons,Nat.succ_mul]
      omega

/-- Input index registers are read sequentially. Fixed lists are loaded
by the same loop. The output order is lexicographic. -/
def fetch (xs : List α) := prepend id [] xs

lemma fetch_eq (xs : List α) : fetch xs = (xs,2+16*xs.length) := by
  simp [fetch,prepend_eq]

def pairs (a : CodeList α) (b : CodeList β) : CodeList (α × β) :=
  let u := cross b.1 a.1
  (u.1,a.2+b.2+u.2)

lemma pairs_eq (xs : List α) (ys : List β) (a b : ℕ) :
    pairs (xs,a) (ys,b) = (xs ×ˢ ys,a+b+crossCost xs.length ys.length) := by
  simp only [pairs,cross_eq]

def joinTags (a : CodeList α) (b : CodeList β) : CodeList (α ⊕ β) :=
  let r : CodeList (α ⊕ β) := prepend Sum.inr [] b.1
  let l := prepend Sum.inl r.1 a.1
  (l.1,a.2+b.2+r.2+l.2)

def optional (a : CodeList α) : CodeList (Option α) :=
  let z := prepend some [] a.1
  (none::z.1,a.2+z.2+2)

def portList (e : ℕ) : CodeList (Port e) :=
  pairs (fetch (List.finRange e)) (fetch (List.finRange 3))

def colList (e : ℕ) : CodeList (Column e) :=
  pairs (pairs (portList e) (fetch [false,true])) (fetch [false,true])

def rowList (v e d : ℕ) : CodeList (Row v e d) :=
  joinTags (pairs (fetch (List.finRange v)) (fetch (List.finRange 4)))
    (pairs (portList e) (optional (pairs (fetch [false,true]) (fetch (List.finRange d)))))

def portTime (e : ℕ) := (2+16*e)+(2+16*3)+crossCost e 3
def colTime (e : ℕ) := (portTime e+34+crossCost (e*3) 2)+34+crossCost (e*3*2) 2

def rowTime (v e d : ℕ) :=
  let h := (2+16*v)+66+crossCost v 4
  let p := 34+(2+16*d)+crossCost 2 d+(2+16*(2*d))+2
  let g := portTime e+p+crossCost (e*3) (2*d+1)
  h+g+(2+16*(e*3*(2*d+1)))+(2+16*(v*4))

lemma product_size (xs : List α) (ys : List β) :
    (xs ×ˢ ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change ((ys.map (Prod.mk x)) ++ (xs ×ˢ ys)).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

lemma port_eq (e : ℕ) : portList e = (ports e,portTime e) := by
  rw [portList,fetch_eq,fetch_eq,pairs_eq,List.length_finRange,List.length_finRange]
  rfl

lemma columns_eq (e : ℕ) : colList e = (columns e,colTime e) := by
  simp only [colList,port_eq,fetch_eq,pairs_eq,ports,product_size,List.length_finRange]
  rfl

lemma rows_eq (v e d : ℕ) : rowList v e d = (rows v e d,rowTime v e d) := by
  simp only [rowList,port_eq,fetch_eq,pairs_eq,joinTags,optional,prepend_eq,
    List.append_nil,ports,product_size,List.length_finRange,List.length_map,List.length_cons]
  rfl

variable {v e : ℕ}

/-- Both cartesian address buffers, both tables and the index lists
are materialized. The graph and matrix use the same column list. -/
def produce (G : Ends v e) (d : ℕ) :=
  let rs := rowList v e d
  let cs := colList e
  let a := cross rs.1 cs.1
  let b := cross cs.1 cs.1
  let s := emit G (fun p : Column e × Row v e d => pixel p.1 p.2) a.1
  let g := emit G (fun p : Column e × Column e => link p.1 p.2) b.1
  ((rs.1,cs.1,s.1,g.1),rs.2+cs.2+a.2+b.2+s.2+g.2+8)

def indexTime (v e d : ℕ) :=
  rowTime v e d+colTime e+crossCost (colCount e) (rowCount v e d)+
    crossCost (colCount e) (colCount e)

lemma produce_eq (G : Ends v e) (d : ℕ) :
    produce G d = ((rows v e d,columns e,(writeMatrix G d).1,(writeGraph G).1),
      indexTime v e d+(writeMatrix G d).2+(writeGraph G).2+8) := by
  simp only [produce,rows_eq,columns_eq,cross_eq,(sizes v e d).1,(sizes v e d).2]
  rfl

set_option maxHeartbeats 800000 in
lemma time_bound (G : Ends v e) (d : ℕ) :
    (produce G d).2 ≤ (8192+4096*d)*(v+e+1)^2 := by
  rw [produce_eq]
  have h := (writer_work G d).2.2
  let q := 7866+16233*v+15606*e+8192*v^2+14800*v*e+1964*e^2+
    d*(4016+8192*v+8000*e+4096*v^2+8192*v*e+1720*e^2)
  change indexTime v e d+(writeMatrix G d).2+(writeGraph G).2+8 ≤ _
  rw [Nat.add_assoc (indexTime v e d) _ _]
  refine (Nat.add_le_add_right (Nat.add_le_add_left h (indexTime v e d)) 8).trans ?_
  refine (Nat.le_add_right _ q).trans_eq ?_
  unfold indexTime colTime rowTime portTime crossCost rowCount colCount q
  ring

theorem counted_reduction (b : ℕ) (hb : 2 ≤ b) (G : Ends v e) (hd : DegreeFour G) :
    let t := produce G (b-1)
    let rs := t.1.1
    let cs := t.1.2.1
    let S := fun i x => atBit t.1.2.2.1 (i,x)
    let g := fun i j => atBit t.1.2.2.2 (i,j)
    Certificates.Enum rs ∧ Certificates.Enum cs ∧
    InNP (problem b) ∧
    t.2 ≤ (8192+4096*(b-1))*(v+e+1)^2 ∧
    (Colourable G ↔ problem b (Row v e (b-1)) (Column e) rs S g) ∧
    (Colourable G ↔ ∃ B, (run (code b) rs cs S B g).1 = true) ∧
    ∀ B, (run (code b) rs cs S B g).2 ≤ 256*(rs.length+1)*(cs.length+1)*(cs.length+1) := by
  obtain ⟨hn,he,_⟩ := degree_four_karp b hb G hd
  obtain ⟨_,hc,_,hv⟩ := EncodedTime.encoded_colouring b hb G hd
  have hw := time_bound G (b-1)
  rw [produce_eq] at hw ⊢
  exact ⟨rows_all _ _ _,columns_all _,hn,hw,he,hc,hv⟩

end PersistentPhylogeny.AddressLists
