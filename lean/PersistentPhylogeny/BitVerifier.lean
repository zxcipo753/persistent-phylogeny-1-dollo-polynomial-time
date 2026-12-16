module

public import PersistentPhylogeny.Encoding

@[expose] public section

/-! A finite, uniform verifier language. Three tables store the input
matrix, its proposed loss bits, and the column graph. Indices refer to
the supplied row and column order. A row instruction reads one bit or
performs a Boolean operation. Pair instructions count over all rows,
read the adjacency table and test the counts. There is no set-valued
instruction, variable-length literal or per-instance program advice. -/
namespace PersistentPhylogeny.BitVerifier

open Hereditary Blocks Certificates UnitBudget

inductive Bit where
  | supportL | lossL | supportR | lossR
  | inv (p : Bit)
  | both (p q : Bit)
  | either (p q : Bit)

inductive Test where
  | edge
  | absent (p : Bit)
  | budget (p q : Bit) (b : ℕ)
  | inv (p : Test)
  | both (p q : Test)

variable {α ι : Type}

abbrev Matrix (α ι : Type) := ι → α → Bool
abbrev Adj (ι : Type) := ι → ι → Bool

def Bit.read (S B : Matrix α ι) (i j : ι) (x : α) : Bit → Bool × ℕ
  | .supportL => (S i x,1)
  | .supportR => (S j x,1)
  | .lossL => (B i x,1)
  | .lossR => (B j x,1)
  | .inv p =>
    let a := p.read S B i j x
    (!a.1,a.2+1)
  | .both p q =>
    let a := p.read S B i j x
    let b := q.read S B i j x
    (a.1 && b.1,a.2+b.2+1)
  | .either p q =>
    let a := p.read S B i j x
    let b := q.read S B i j x
    (a.1 || b.1,a.2+b.2+1)

def Bit.size : Bit → ℕ
  | .supportL | .supportR | .lossL | .lossR => 1
  | .inv p => p.size+1
  | .both p q | .either p q => p.size+q.size+1

lemma bit_work (p : Bit) (S B : Matrix α ι) (i j : ι) (x : α) :
    (p.read S B i j x).2 = p.size := by
  induction p <;> simp_all only [Bit.read,Bit.size]

/-- The empty case initializes the accumulator and checks the loop guard.
Each iteration reads an index, advances the cursor, adds one bit and tests
the loop guard. The price of the bit itself comes from its execution. -/
def count (p : Bit) (S B : Matrix α ι) (i j : ι) : List α → ℕ × ℕ
  | [] => (0,2)
  | x :: xs =>
    let a := p.read S B i j x
    let b := count p S B i j xs
    (if a.1 then b.1+1 else b.1,b.2+(a.2+4))

lemma count_spec (p : Bit) (S B : Matrix α ι) (i j : ι) (rs : List α) :
    (count p S B i j rs).1 =
      (census (fun x => (p.read S B i j x).1) rs).1 ∧
    (count p S B i j rs).2 = 2 + rs.length*(p.size+4) := by
  induction rs with
  | nil => simp [count,census]
  | cons x xs ih =>
    simp [count,census,ih.1,ih.2,bit_work,List.length_cons,Nat.succ_mul,Nat.add_assoc]

def Test.execute (rs : List α) (S B : Matrix α ι) (g : Adj ι) (i j : ι) : Test → Bool × ℕ
  | .edge => (g i j,1)
  | .absent p =>
    let a := count p S B i j rs
    (decide (a.1 = 0),a.2+1)
  | .budget p q b =>
    let a := count p S B i j rs
    let c := count q S B i j rs
    (decide (a.1+c.1 ≤ b),a.2+c.2+2)
  | .inv p =>
    let a := p.execute rs S B g i j
    (!a.1,a.2+1)
  | .both p q =>
    let a := p.execute rs S B g i j
    let b := q.execute rs S B g i j
    (a.1 && b.1,a.2+b.2+1)

def Test.work (n : ℕ) : Test → ℕ
  | .edge => 1
  | .absent p => 2+n*(p.size+4)+1
  | .budget p q _ => (2+n*(p.size+4))+(2+n*(q.size+4))+2
  | .inv p => p.work n + 1
  | .both p q => p.work n + q.work n + 1

lemma pair_work (p : Test) (rs : List α) (S B : Matrix α ι) (g : Adj ι) (i j : ι) :
    (p.execute rs S B g i j).2 = p.work rs.length := by
  induction p <;> simp_all only [Test.execute,Test.work,(count_spec _ _ _ _ _ _).2]

def loop (f : ι → Bool × ℕ) : List ι → Bool × ℕ
  | [] => (true,2)
  | i :: xs =>
    let a := f i
    let c := loop f xs
    (a.1 && c.1,c.2+(a.2+4))

lemma loop_spec (f : ι → Bool × ℕ) (k : ℕ) (hf : ∀ i, (f i).2 = k) (xs : List ι) :
    ((loop f xs).1 = true ↔ ∀ i ∈ xs, (f i).1 = true) ∧
    (loop f xs).2 = 2 + xs.length*(k+4) := by
  induction xs with
  | nil => simp [loop]
  | cons x xs ih =>
    simp [loop,Bool.and_eq_true,ih.1,ih.2,hf,
      List.length_cons,Nat.succ_mul,Nat.add_assoc]

def run (p : Test) (rs : List α) (cs : List ι) (S B : Matrix α ι) (g : Adj ι) :=
  loop (fun i => loop (fun j => p.execute rs S B g i j) cs) cs

lemma run_spec (p : Test) (rs : List α) (cs : List ι) (hc : Enum cs)
    (S B : Matrix α ι) (g : Adj ι) :
    ((run p rs cs S B g).1 = true ↔ ∀ i j, (p.execute rs S B g i j).1 = true) ∧
    (run p rs cs S B g).2 = 2 + cs.length*((2 + cs.length*(p.work rs.length+4))+4) := by
  have h := fun i => loop_spec (fun j => p.execute rs S B g i j)
    _ (pair_work p rs S B g i) cs
  have z := loop_spec (fun i => loop (fun j => p.execute rs S B g i j) cs)
    _ (fun i => (h i).2) cs
  exact ⟨z.1.trans ⟨fun H i j => (h i).1.mp (H i (hc.2 i)) j (hc.2 j),
    fun H i _ => (h i).1.mpr (fun j _ => H i j)⟩,z.2⟩

def compatibleBits (p q : Bit) : Test :=
  .inv (.both (.inv (.absent (.both p q)))
    (.both (.inv (.absent (.both p (.inv q)))) (.inv (.absent (.both q (.inv p))))))

def code (b : ℕ) : Test :=
  let a := Bit.either .supportL .lossL
  let c := Bit.either .supportR .lossR
  .both (.both (.absent (.both .lossL .supportL))
    (.inv (.both .edge (.inv (.budget .lossL .lossR b)))))
    (.both (compatibleBits a c) (.both (compatibleBits a .lossR)
      (.both (compatibleBits .lossL c) (compatibleBits .lossL .lossR))))

variable [DecidableEq α]

def decode (rs : List α) (S : Matrix α ι) (i : ι) : Finset α :=
  (rs.filter (S i)).toFinset

def encode (S : ι → Finset α) : Matrix α ι := fun i x => decide (x ∈ S i)

lemma read_decode (rs : List α) (hr : Enum rs) (S : Matrix α ι) (i : ι) (x : α) :
    x ∈ decode rs S i ↔ S i x = true := by simp [decode,hr.2 x]

lemma roundtrip (rs : List α) (hr : Enum rs) (B : ι → Finset α) :
    decode rs (encode B) = B := by
  funext i
  ext x
  rw [read_decode rs hr,encode,decide_eq_true_eq]

def den (rs : List α) (S B : Matrix α ι) (i j : ι) (p : Bit) : Finset α :=
  (rs.filter (fun x => (p.read S B i j x).1)).toFinset

lemma den_card (rs : List α) (hr : Enum rs) (S B : Matrix α ι) (i j : ι) (p : Bit) :
    (count p S B i j rs).1 = (den rs S B i j p).card := by
  rw [(count_spec p S B i j rs).1,census_spec,den,List.toFinset_card_of_nodup (hr.1.filter _)]

lemma mem_den (rs : List α) (hr : Enum rs) (S B : Matrix α ι) (i j : ι) (p : Bit) (x : α) :
    x ∈ den rs S B i j p ↔ (p.read S B i j x).1 = true := by
  simp [den,hr.2 x]

lemma den_both (rs : List α) (hr : Enum rs) (S B : Matrix α ι) (i j : ι) (p q : Bit) :
    den rs S B i j (.both p q) = den rs S B i j p ∩ den rs S B i j q := by
  ext x
  simp only [Finset.mem_inter,mem_den rs hr,Bit.read,Bool.and_eq_true]

lemma den_diff (rs : List α) (hr : Enum rs) (S B : Matrix α ι) (i j : ι) (p q : Bit) :
    den rs S B i j (.both p (.inv q)) = den rs S B i j p \ den rs S B i j q := by
  ext x
  simp [Finset.mem_sdiff,mem_den rs hr,Bit.read]

lemma neg_true (a : Bool) : (!a) = true ↔ ¬ a = true := by cases a <;> decide

lemma compatible_spec (rs : List α) (hr : Enum rs) (S B : Matrix α ι) (g : Adj ι) (i j : ι)
    (p q : Bit) :
    ((compatibleBits p q).execute rs S B g i j).1 = true ↔
      ¬ Crosses (den rs S B i j p) (den rs S B i j q) := by
  simp only [compatibleBits,Test.execute,den_card rs hr,decide_eq_true_eq,
    neg_true,Bool.and_eq_true,Finset.card_eq_zero,den_diff rs hr,den_both rs hr,
    Crosses,Finset.nonempty_iff_ne_empty]

lemma pair_spec (b : ℕ) (rs : List α) (hr : Enum rs) (S B : Matrix α ι) (g : Adj ι)
    (i j : ι) :
    ((code b).execute rs S B g i j).1 = true ↔
      (Disjoint (decode rs B i) (decode rs S i) ∧
        (g i j = true → (decode rs B i).card + (decode rs B j).card ≤ b)) ∧
      PairOK (decode rs S i) (decode rs B i) (decode rs S j) (decode rs B j) := by
  have hl : den rs S B i j (.either .supportL .lossL) =
      decode rs S i ∪ decode rs B i := by
    ext x
    simp only [mem_den rs hr,read_decode rs hr,Bit.read,Bool.or_eq_true,Finset.mem_union]
  have hr' : den rs S B i j (.either .supportR .lossR) =
      decode rs S j ∪ decode rs B j := by
    ext x
    simp only [mem_den rs hr,read_decode rs hr,Bit.read,Bool.or_eq_true,Finset.mem_union]
  have ha : den rs S B i j .lossL = decode rs B i := rfl
  have hc : den rs S B i j .lossR = decode rs B j := rfl
  have hd : den rs S B i j .supportL = decode rs S i := rfl
  simp only [code,Test.execute,Bool.and_eq_true,compatible_spec rs hr,
    den_card rs hr,den_both rs hr,ha,hc,hd,hl,hr',PairOK,decide_eq_true_eq,
    Finset.card_eq_zero,Finset.disjoint_iff_inter_eq_empty,neg_true]; tauto

theorem bit_certificate (rs : List α) (cs : List ι) (hr : Enum rs) (hc : Enum cs)
    (S B : Matrix α ι) (g : Adj ι) (b : ℕ) :
    ((run (code b) rs cs S B g).1 = true ↔
      Valid (decode rs S) (decode rs B) ∧
        ∀ i j, g i j = true → (decode rs B i).card + (decode rs B j).card ≤ b) ∧
    (run (code b) rs cs S B g).2 =
      2+cs.length*((2+cs.length*((code b).work rs.length+4))+4) := by
  obtain ⟨ha,hb⟩ := run_spec (code b) rs cs hc S B g
  refine ⟨ha.trans ?_,hb⟩
  constructor
  · intro h
    have ok := fun i j => (pair_spec b rs hr S B g i j).mp (h i j)
    exact ⟨⟨fun i => (ok i i).1.1,fun i j => (ok i j).2⟩,fun i j => (ok i j).1.2⟩
  · rintro ⟨hv,hg⟩ i j
    exact (pair_spec b rs hr S B g i j).mpr ⟨⟨hv.1 i,hg i j⟩,hv.2 i j⟩

/-- The input has explicit index lists, one word per bit of S and g.
The nondeterministic certificate has one bit at each matrix address.
One fixed piece of verifier code must serve every pair of dimensions. -/
abbrev Language := ∀ (α ι : Type) [DecidableEq α], List α → Matrix α ι → Adj ι → Prop

def InNP (P : Language) : Prop :=
  ∃ (p : Test) (C : ℕ), ∀ (α ι : Type) [DecidableEq α] (rs : List α) (cs : List ι),
    Enum rs → Enum cs → ∀ (S : Matrix α ι) (g : Adj ι),
    (P α ι rs S g ↔ ∃ B, (run p rs cs S B g).1 = true) ∧
    rs.length*cs.length ≤ rs.length+cs.length+rs.length*cs.length+cs.length*cs.length+1 ∧
    ∀ B, (run p rs cs S B g).2 ≤ C*(rs.length+1)*(cs.length+1)*(cs.length+1)

def problem (b : ℕ) (A I : Type) [DecidableEq A] (rs : List A) (S : Matrix A I) (g : Adj I) : Prop :=
  ∃ B, Valid (decode rs S) B ∧ ∀ i j, g i j = true → (B i).card + (B j).card ≤ b

theorem shared_encoding {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) :
    problem b (Fin n) (Fin m) (List.finRange n) (encode S) g ↔ Shared S g b := by
  unfold problem
  rw [roundtrip _ (Encoding.enumFin n)]
  rfl

lemma code_bound (b n : ℕ) : (code b).work n + 4 ≤ 256*(n+1) := by
  simp only [code,compatibleBits,Test.work,Bit.size]
  omega

lemma verification_bound (b n m : ℕ) :
    2 + m*((2+m*((code b).work n+4))+4) ≤ 256*(n+1)*(m+1)*(m+1) := by
  have h₁ : 6*m ≤ 256*(n+1)*m := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ 2+m*((2+m*(256*(n+1)))+4) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (code_bound b n)) _) _)) _
    _ = 2 + 6*m + 256*(n+1)*m*m := by ring
    _ ≤ 256*(n+1) + (256*(n+1)*m + 256*(n+1)*m) + 256*(n+1)*m*m := by omega
    _ = _ := by ring

theorem in_np (b : ℕ) : InNP (problem b) := by
  refine ⟨code b,256,?_⟩
  intro A I inst rs cs hr hc S g
  let n := rs.length
  let m := cs.length
  have h := fun B => bit_certificate _ _ hr hc S B g b
  refine ⟨?_,by omega,?_⟩
  · constructor
    · rintro ⟨B,hB⟩
      refine ⟨encode B,(h _).1.mpr ?_⟩
      rw [roundtrip _ hr]
      exact hB
    · rintro ⟨B,hB⟩
      exact ⟨_,(h B).1.mp hB⟩
  · intro B
    rw [(h B).2]
    change 2 + m*((2+m*((code b).work n+4))+4) ≤ 256*(n+1)*(m+1)*(m+1)
    exact verification_bound b n m

end PersistentPhylogeny.BitVerifier
