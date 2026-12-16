module

public import PersistentPhylogeny.Certificates
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.ProdSigma

@[expose] public section

/-! A uniform writer for the reduction, including its row and column
enumerations. An output record contains a column, its set of one entries
and its partner. The cost counts the cell tests, one write per bit and
one partner write per column. -/
namespace PersistentPhylogeny.Encoding

open Certificates Matching Blocks

variable {α β : Type} {v e d : ℕ}

lemma enumFin (n : ℕ) : Enum (List.finRange n) :=
  ⟨List.nodup_finRange _,List.mem_finRange⟩

lemma enumBit : Enum [false,true] := by
  refine ⟨by decide,?_⟩
  intro x
  cases x <;> simp

lemma enumProd {xs : List α} {ys : List β} (hx : Enum xs) (hy : Enum ys) :
    Enum (xs ×ˢ ys) := by
  refine ⟨hx.1.product hy.1,?_⟩
  rintro ⟨x,y⟩
  exact List.mem_product.mpr ⟨hx.2 x,hy.2 y⟩

lemma enumOption {xs : List α} (h : Enum xs) : Enum (none :: xs.map some) := by
  constructor
  · exact List.nodup_cons.mpr ⟨by simp,h.1.map (fun _ _ e => Option.some_injective _ e)⟩
  · intro o
    cases o with
    | none => exact List.mem_cons_self
    | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,h.2 x,rfl⟩)

lemma enumSum {xs : List α} {ys : List β} (hx : Enum xs) (hy : Enum ys) :
    Enum (xs.map (Sum.inl : α → α ⊕ β) ++ ys.map Sum.inr) := by
  constructor
  · refine (hx.1.map (fun _ _ e => Sum.inl.inj e)).append
      (hy.1.map (fun _ _ e => Sum.inr.inj e)) ?_
    intro z hz hz'
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨b,_,he⟩ := List.mem_map.mp hz'
    contradiction
  · rintro (x|y)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,hx.2 x,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨y,hy.2 y,rfl⟩)

def ports (e : ℕ) : List (Port e) := List.finRange e ×ˢ List.finRange 3

def columns (e : ℕ) : List (Column e) :=
  (ports e ×ˢ [false,true]) ×ˢ [false,true]

def rows (v e d : ℕ) : List (Row v e d) :=
  ((List.finRange v ×ˢ List.finRange 4).map Sum.inl) ++
  ((ports e ×ˢ (none :: ([false,true] ×ˢ List.finRange d).map some)).map Sum.inr)

lemma columns_all (e : ℕ) : Enum (columns e) :=
  enumProd (enumProd (enumProd (enumFin e) (enumFin 3)) enumBit) enumBit

lemma rows_all (v e d : ℕ) : Enum (rows v e d) :=
  enumSum (enumProd (enumFin v) (enumFin 4))
    (enumProd (enumProd (enumFin e) (enumFin 3)) (enumOption (enumProd enumBit (enumFin d))))

lemma length_enum [DecidableEq α] [Fintype α] {xs : List α} (h : Enum xs) :
    xs.length = Fintype.card α := by
  have he : xs.toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset,h.2,Finset.mem_univ]
  rw [← List.toFinset_card_of_nodup h.1,he,Finset.card_univ]

theorem sizes (v e d : ℕ) :
    (rows v e d).length = v*4 + (e*3)*(2*d+1) ∧ (columns e).length = e*3*2*2 := by
  rw [length_enum (rows_all v e d),length_enum (columns_all e)]
  exact dimensions v e d

def writeRows (G : Ends v e) (c : Column e) : List (Row v e d) → Finset (Row v e d) × ℕ
  | [] => (∅,0)
  | x :: xs =>
    let a := writeCell G x c
    let b := writeRows G c xs
    (if a.1 then insert x b.1 else b.1,a.2+1+b.2)

lemma writeRows_spec (G : Ends v e) (c : Column e) (xs : List (Row v e d)) :
    (∀ x, x ∈ (writeRows G c xs).1 ↔ x ∈ xs ∧ x ∈ supports G d c) ∧
      (writeRows G c xs).2 ≤ xs.length*3 := by
  induction xs with
  | nil => simp [writeRows]
  | cons y ys ih =>
    obtain ⟨he,hc⟩ := cell_spec G y c
    constructor
    · intro x
      rw [writeRows]
      dsimp only
      by_cases hy : (writeCell G y c).1 = true
      · simp only [hy,↓reduceIte,Finset.mem_insert,ih.1,List.mem_cons]
        by_cases hx : x = y
        · subst x
          simp [he.mp hy]
        · simp only [hx,false_or]
      · simp only [Bool.eq_false_iff.mpr hy,Bool.false_eq_true,↓reduceIte,ih.1,List.mem_cons]
        have hn := mt he.mpr hy
        by_cases hx : x = y
        · subst x
          simp [hn]
        · simp only [hx,false_or]
    · exact (Nat.add_le_add (Nat.succ_le_succ hc) ih.2).trans
        (by rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm])

abbrev Entry (v e d : ℕ) := Column e × Finset (Row v e d) × Column e

def writeList (G : Ends v e) (d : ℕ) : List (Column e) → List (Entry v e d) × ℕ
  | [] => ([],0)
  | c :: cs =>
    let a := writeRows G c (rows v e d)
    let r := writeList G d cs
    ((c,a.1,mate c) :: r.1,a.2+1+r.2)

def readEntry (i : Column e) : List (Entry v e d) → Finset (Row v e d) × Column e
  | [] => (∅,i)
  | p :: ps => if i = p.1 then p.2 else readEntry i ps

lemma writeList_spec (G : Ends v e) (d : ℕ) (cs : List (Column e)) :
    (∀ i ∈ cs, readEntry i (writeList G d cs).1 = (supports G d i,mate i)) ∧
    (writeList G d cs).2 ≤ cs.length * ((rows v e d).length*3+1) := by
  induction cs with
  | nil => simp [writeList]
  | cons c cs ih =>
    obtain ⟨hv,hc⟩ := writeRows_spec G c (rows v e d)
    refine ⟨?_,(Nat.add_le_add (Nat.succ_le_succ hc) ih.2).trans
      (by rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm])⟩
    intro i hi
    rw [writeList]
    dsimp only
    rw [readEntry]
    by_cases he : i = c
    · subst i
      simp only [↓reduceIte]
      refine Prod.ext ?_ rfl
      ext x
      exact (hv x).trans (and_iff_right ((rows_all v e d).2 x))
    · simp only [he,↓reduceIte]
      exact ih.1 _ ((List.mem_cons.mp hi).resolve_left he)

def encode (G : Ends v e) (b : ℕ) := writeList G (b-1) (columns e)

def checkEncoded (G : Ends v e) (b : ℕ) (B : Column e → Finset (Row v e (b-1))) :=
  let entry := fun i => readEntry i (encode G b).1
  verify (rows v e (b-1)) (columns e) (fun i => (entry i).1) B
    (fun i j => decide (j = (entry i).2)) b

theorem encode_spec (G : Ends v e) (b : ℕ) :
    (∀ i, readEntry i (encode G b).1 = (supports G (b-1) i,mate i)) ∧
    (encode G b).2 ≤ (e*3*2*2) * ((v*4+(e*3)*(2*(b-1)+1))*3+1) := by
  obtain ⟨h,w⟩ := writeList_spec G (b-1) (columns e)
  rw [(sizes v e (b-1)).1,(sizes v e (b-1)).2] at w
  exact ⟨fun i => h i ((columns_all e).2 i),w⟩

theorem encoded_reduction (G : Ends v e) (b : ℕ) (hb : 2 ≤ b) :
    (Colourable G ↔ ∃ B, (checkEncoded G b B).1 = true) ∧
    (∀ i, mate (mate (e := e) i) = i ∧ mate i ≠ i) ∧
    (∀ B, (checkEncoded G b B).2 =
      (e*3*2*2) * ((e*3*2*2) * (15*(v*4+(e*3)*(2*(b-1)+1))))) := by
  have he : ∀ B, checkEncoded G b B =
      verify (rows v e (b-1)) (columns e) (supports G (b-1)) B links b := by
    intro B
    unfold checkEncoded links
    simp only [(encode_spec G b).1]
  obtain ⟨hv,hc⟩ := matching_certificate G b hb _ _ (rows_all v e (b-1)) (columns_all e)
  refine ⟨?_,perfect,?_⟩
  · simp only [he]
    exact hv
  · intro B
    rw [he,hc,(sizes v e (b-1)).1,(sizes v e (b-1)).2]

end PersistentPhylogeny.Encoding
