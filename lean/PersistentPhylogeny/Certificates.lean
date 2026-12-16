module

public import PersistentPhylogeny.UnitBudget
public import PersistentPhylogeny.Matching

@[expose] public section

/-! A loss certificate contains one bit per matrix cell. The verifier sweeps
all pairs of columns, including diagonal pairs. It counts applications of a
row predicate in the same fold that computes the cardinalities. -/
namespace PersistentPhylogeny.Certificates

open Blocks Hereditary UnitBudget

variable {α ι : Type}

def census (p : α → Bool) : List α → ℕ × ℕ
  | [] => (0,0)
  | x :: xs =>
    let t := census p xs
    (if p x then t.1 + 1 else t.1, t.2 + 1)

lemma census_spec (p : α → Bool) (xs : List α) :
    census p xs = ((xs.filter p).length,xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [census, ih, h]

def scan (f : ι → Bool × ℕ) : List ι → Bool × ℕ
  | [] => (true,0)
  | x :: xs =>
    let h := f x
    let r := scan f xs
    (h.1 && r.1,h.2 + r.2)

lemma scan_spec (f : ι → Bool × ℕ) (cs : List ι) (k : ℕ) (hc : ∀ i, (f i).2 = k) :
    ((scan f cs).1 = true ↔ ∀ i ∈ cs, (f i).1 = true) ∧ (scan f cs).2 = cs.length*k := by
  induction cs with
  | nil => simp [scan]
  | cons i cs ih =>
    change (((f i).1 && (scan f cs).1) = true ↔ _) ∧ (f i).2 + (scan f cs).2 = _
    constructor
    · rw [Bool.and_eq_true,ih.1,List.forall_mem_cons]
    · rw [hc,ih.2,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

variable [DecidableEq α] {rs : List α}

def Enum (rs : List α) : Prop := rs.Nodup ∧ ∀ x, x ∈ rs

def size (rs : List α) (S : Finset α) := census (fun x => decide (x ∈ S)) rs

lemma size_spec (hr : Enum rs) (S : Finset α) : size rs S = (S.card,rs.length) := by
  let p := fun x => decide (x ∈ S)
  have he : (rs.filter p).toFinset = S := by
    ext x
    simp [p,hr.2 x]
  have hc := List.toFinset_card_of_nodup (hr.1.filter p)
  rw [he] at hc
  exact (census_spec p rs).trans (congrArg (fun v => (v,rs.length)) hc.symm)

def compatible (rs : List α) (A B : Finset α) : Bool × ℕ :=
  let x := size rs (A ∩ B)
  let y := size rs (A \ B)
  let z := size rs (B \ A)
  (decide (¬ (0 < x.1 ∧ 0 < y.1 ∧ 0 < z.1)),x.2 + y.2 + z.2)

lemma compatible_spec (hr : Enum rs) (A B : Finset α) :
    ((compatible rs A B).1 = true ↔ ¬ Crosses A B) ∧ (compatible rs A B).2 = 3*rs.length := by
  simp only [compatible,size_spec hr,decide_eq_true_eq,Finset.card_pos,Crosses]
  exact ⟨trivial,by omega⟩

def inspect (rs : List α) (s u t v : Finset α) (edge : Bool) (b : ℕ) : Bool × ℕ :=
  let d := size rs (u ∩ s)
  let x := size rs u
  let y := size rs v
  let p := compatible rs (s ∪ u) (t ∪ v)
  let q := compatible rs (s ∪ u) v
  let r := compatible rs u (t ∪ v)
  let w := compatible rs u v
  (decide (d.1 = 0 ∧ (edge = true → x.1+y.1 ≤ b)) &&
    (p.1 && (q.1 && (r.1 && w.1))),d.2+x.2+y.2+p.2+q.2+r.2+w.2)

lemma inspect_spec (hr : Enum rs) (s u t v : Finset α) (edge : Bool) (b : ℕ) :
    ((inspect rs s u t v edge b).1 = true ↔
      (Disjoint u s ∧ (edge = true → u.card + v.card ≤ b)) ∧ PairOK s u t v) ∧
    (inspect rs s u t v edge b).2 = 15 * rs.length := by
  have hp := compatible_spec hr (s ∪ u) (t ∪ v)
  have hq := compatible_spec hr (s ∪ u) v
  have hx := compatible_spec hr u (t ∪ v)
  have hw := compatible_spec hr u v
  constructor
  · simp only [inspect,size_spec hr,Bool.and_eq_true,decide_eq_true_eq,hp.1,hq.1,hx.1,hw.1,
      Finset.card_eq_zero,Finset.disjoint_iff_inter_eq_empty,PairOK]
  · simp only [inspect,size_spec hr,hp.2,hq.2,hx.2,hw.2]
    omega

def verify (rs : List α) (cs : List ι) (S B : ι → Finset α) (g : ι → ι → Bool)
    (b : ℕ) : Bool × ℕ :=
  scan (fun i => scan (fun j => inspect rs (S i) (B i) (S j) (B j) (g i j) b) cs) cs

theorem verify_spec (hr : Enum rs) (cs : List ι) (hc : ∀ i, i ∈ cs)
    (S B : ι → Finset α) (g : ι → ι → Bool) (b : ℕ) :
    ((verify rs cs S B g b).1 = true ↔
      Valid S B ∧ ∀ i j, g i j = true → (B i).card + (B j).card ≤ b) ∧
    (verify rs cs S B g b).2 = cs.length * (cs.length * (15 * rs.length)) := by
  let f := fun i j => inspect rs (S i) (B i) (S j) (B j) (g i j) b
  have inner := fun i => scan_spec (f i) cs (15*rs.length)
    (fun j => (inspect_spec hr _ _ _ _ _ _).2)
  have outer := scan_spec (fun i => scan (f i) cs) cs (cs.length*(15*rs.length))
    (fun i => (inner i).2)
  refine ⟨outer.1.trans ?_,outer.2⟩
  constructor
  · intro h
    have ok := fun i j => (inspect_spec hr (S i) (B i) (S j) (B j) (g i j) b).1.mp
      ((inner i).1.mp (h i (hc i)) j (hc j))
    exact ⟨⟨fun i => (ok i i).1.1,fun i j => (ok i j).2⟩,fun i j => (ok i j).1.2⟩
  · rintro ⟨hv,hb⟩ i _
    exact (inner i).1.mpr (fun j _ => (inspect_spec hr _ _ _ _ _ _).1.mpr
      ⟨⟨hv.1 i,hb i j⟩,hv.2 i j⟩)

theorem certificate {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) :
    (Shared S g b ↔ ∃ B, (verify (List.finRange n) (List.finRange m) S B g b).1 = true) ∧
    ∀ B, (verify (List.finRange n) (List.finRange m) S B g b).2 = m * (m * (15*n)) := by
  have hr : Enum (List.finRange n) := ⟨List.nodup_finRange _, List.mem_finRange⟩
  have h := fun B => verify_spec hr (List.finRange m) List.mem_finRange S B g b
  exact ⟨exists_congr (fun B => (h B).1.symm),fun B => by
    simpa only [List.length_finRange] using (h B).2⟩

open Matching

def links {e : ℕ} (i j : Column e) := decide (j = mate i)

theorem matching_certificate {v e : ℕ} (G : Ends v e) (b : ℕ) (hb : 2 ≤ b)
    (rows : List (Row v e (b-1))) (cols : List (Column e))
    (hr : Enum rows) (hc : Enum cols) :
    (Colourable G ↔ ∃ B, (verify rows cols (supports G (b-1)) B links b).1 = true) ∧
    ∀ B, (verify rows cols (supports G (b-1)) B links b).2 =
      cols.length * (cols.length * (15 * rows.length)) := by
  have h := fun B => verify_spec hr cols hc.2 (supports G (b-1)) B links b
  refine ⟨(reduction G b hb).trans ?_,fun B => (h B).2⟩
  have eq : b - 1 + 1 = b := by omega
  constructor
  · rintro ⟨B,hv,hl⟩
    refine ⟨B,(h B).1.mpr ⟨hv,?_⟩⟩
    rintro ⟨p,s⟩ j he
    have he' : j = mate (p,s) := of_decide_eq_true he
    subst j
    have hp := hl p
    rw [eq] at hp
    cases s
    · exact hp
    · exact (Nat.add_comm _ _).trans_le hp
  · rintro ⟨B,ha⟩
    obtain ⟨hv,hl⟩ := (h B).1.mp ha
    refine ⟨B,hv,?_⟩
    intro p
    rw [eq]
    exact hl (p,false) (p,true) (by simp [links,mate])

end PersistentPhylogeny.Certificates
