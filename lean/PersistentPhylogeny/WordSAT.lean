module

public import PersistentPhylogeny.WordMasks
public import PersistentPhylogeny.Elimination
public import PersistentPhylogeny.Encoding

@[expose] public section

/-! A sequential interpreter for the binary elimination circuit. Even a
read scans the preceding buffer. Each address comprises two numbers and
two bits. A row also contains a Boolean payload. There is no call back
to a function that recomputes a preceding layer. -/
namespace PersistentPhylogeny.WordSAT

open Counterexamples Elimination UnitBudget WordMasks

abbrev Buffer (m : ℕ) := List (Address m × Bool)

variable {m : ℕ}

def addresses (m : ℕ) :=
  (List.finRange m ×ˢ [false,true]) ×ˢ (List.finRange m ×ˢ [false,true])

def area (m : ℕ) := (m*2)*(m*2)

lemma enum_addr (m : ℕ) : Certificates.Enum (addresses m) :=
  Encoding.enumProd (Encoding.enumProd (Encoding.enumFin m) Encoding.enumBit)
    (Encoding.enumProd (Encoding.enumFin m) Encoding.enumBit)

lemma address_length (m : ℕ) : (addresses m).length = area m := by
  rw [Encoding.length_enum (enum_addr m)]
  simp [area]

/-- Five word reads, four comparisons and four Boolean conjunctions. -/
def matchesAt (a : Address m) (p : Address m × Bool) : Cost Bool :=
  (decide (a.1.1 = p.1.1.1) && (decide (a.1.2 = p.1.1.2) &&
    (decide (a.2.1 = p.1.2.1) && (decide (a.2.2 = p.1.2.2) && p.2))),13)

def fetch (t : Buffer m) (a : Address m) := existsBit (matchesAt a) t
def contents (t : Buffer m) : Table m := fun a => (fetch t a).1

lemma fetch_spec (t : Buffer m) (a : Address m) :
    ((fetch t a).1 = true ↔ (a,true) ∈ t) ∧ (fetch t a).2 = 2+t.length*17+1 := by
  obtain ⟨hv,hc⟩ := exists_spec (matchesAt a) 13 (fun _ => rfl) t
  refine ⟨hv.trans ?_,hc⟩
  constructor
  · rintro ⟨⟨⟨⟨i,x⟩,⟨j,y⟩⟩,b⟩,hp,h⟩
    simp only [matchesAt,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
    subst i x j y b
    exact hp
  · exact fun h => ⟨_,h,by simp [matchesAt]⟩

/-- Literals in the compiler are signs, single comparisons, or the
disjunction of two comparisons. The literal slot reserves the two
operand pairs, the comparisons, OR, and a write. Each internal node
reads its operands, combines them and writes its output. -/
def eval (t : Buffer m) : Gate m → Cost Bool
  | .bit v => (v,8)
  | .read x y => fetch t (x,y)
  | .both p q =>
    let a := eval t p
    let b := eval t q
    (a.1 && b.1,a.2+b.2+4)
  | .either p q =>
    let a := eval t p
    let b := eval t q
    (a.1 || b.1,a.2+b.2+4)

def tick (m : ℕ) := 8+area m*17

lemma eval_spec (t : Buffer m) (ht : t.length ≤ area m) (p : Gate m) :
    (eval t p).1 = (p.execute (contents t)).1 ∧
    (eval t p).2 ≤ (p.execute (contents t)).2*tick m := by
  have h : 8 ≤ tick m := Nat.le_add_right _ _
  induction p with
  | bit v => exact ⟨rfl,by simpa only [eval,Gate.execute,Nat.one_mul] using h⟩
  | read x y =>
    refine ⟨rfl,?_⟩
    change (fetch t (x,y)).2 ≤ 1*tick m
    rw [(fetch_spec t _).2,Nat.one_mul,tick]
    have := Nat.mul_le_mul_right 17 ht
    omega
  | both p q hp hq =>
    constructor
    · simp only [eval,Gate.execute,hp.1,hq.1]
    · simp only [eval,Gate.execute,Nat.add_mul,Nat.one_mul]
      omega
  | either p q hp hq =>
    constructor
    · simp only [eval,Gate.execute,hp.1,hq.1]
    · simp only [eval,Gate.execute,Nat.add_mul,Nat.one_mul]
      omega

def fill (t : Buffer m) (f : Address m → Gate m) :
    List (Address m) → Cost (Buffer m)
  | [] => ([],2)
  | a :: xs =>
    let h := eval t (f a)
    let r := fill t f xs
    ((a,h.1)::r.1,r.2+(h.2+12))

def layerCost (m k : ℕ) := 2 + area m * (k*tick m+12)

lemma fill_spec (t : Buffer m) (ht : t.length ≤ area m) (f : Address m → Gate m)
    (k : ℕ) (hk : ∀ a, ((f a).execute (contents t)).2 = k) (xs : List (Address m)) :
    (fill t f xs).1 = xs.map (fun a => (a,((f a).execute (contents t)).1)) ∧
    (fill t f xs).2 ≤ 2+xs.length*(k*tick m+12) := by
  induction xs with
  | nil => simp [fill]
  | cons x xs ih =>
    obtain ⟨hv,hc⟩ := eval_spec t ht (f x)
    rw [hk] at hc
    constructor
    · simp only [fill,hv,ih.1,List.map_cons]
    · change (fill t f xs).2 + ((eval t (f x)).2+12) ≤ _
      calc (fill t f xs).2 + ((eval t (f x)).2+12)
          ≤ (2+xs.length*(k*tick m+12)) + (k*tick m+12) :=
            Nat.add_le_add ih.2 (Nat.add_le_add_right hc _)
        _ = 2+(x::xs).length*(k*tick m+12) := by
            rw [List.length_cons,Nat.succ_mul]; omega

def layer (t : Buffer m) (f : Address m → Gate m) :=
  fill t f (addresses m)

lemma layer_spec (t : Buffer m) (ht : t.length ≤ area m) (f : Address m → Gate m)
    (k : ℕ) (hk : ∀ a, ((f a).execute (contents t)).2 = k) :
    contents (layer t f).1 = (materialize (contents t) f).1 ∧
    (layer t f).1.length = area m ∧ (layer t f).2 ≤ layerCost m k := by
  have ⟨hv,hc⟩ := fill_spec t ht f k hk (addresses m)
  rw [address_length] at hc
  refine ⟨?_,by rw [layer,hv,List.length_map,address_length],hc⟩
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [contents,(fetch_spec _ a).1,layer,hv]
  constructor
  · intro ha
    obtain ⟨x,_,he⟩ := List.mem_map.mp ha
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    exact h
  · exact fun hm => List.mem_map.mpr ⟨a,(enum_addr m).2 a,Prod.ext rfl hm⟩

def pivots : List (Fin m) → Buffer m → Cost (Buffer m)
  | [], t => (t,1)
  | i :: is', t =>
    let u := layer t (eliminate i)
    let r := pivots is' u.1
    (r.1,r.2+(u.2+4))

lemma pivots_spec (xs : List (Fin m)) (t : Buffer m) (ht : t.length = area m) :
    contents (pivots xs t).1 = (layers xs (contents t)).1 ∧
    (pivots xs t).1.length = area m ∧
    (pivots xs t).2 ≤ 1+xs.length*(layerCost m 19+4) := by
  induction xs generalizing t with
  | nil => simp [pivots,layers,ht]
  | cons i xs ih =>
    obtain ⟨hv,hl,hc⟩ := layer_spec t ht.le (eliminate i) 19 (fun _ => rfl)
    obtain ⟨he,hl',hw⟩ := ih _ hl
    refine ⟨?_,hl',?_⟩
    · simp only [pivots,layers,he,hv]
    · simp only [pivots,List.length_cons,Nat.succ_mul]
      omega

lemma empty_contents : contents ([] : Buffer m) = fun _ => false := by
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [contents,(fetch_spec _ a).1]
  simp

lemma compile_size (φ : List (Clause2 m)) (p : Address m) :
    ((compile φ p).execute (contents [])).2 = 6*φ.length+1 := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change 5+((compile φ p).execute (contents [])).2+1 = _
    rw [ih,List.length_cons,Nat.mul_succ]
    omega

lemma finish_size (t : Table m) :
    ((finish m).execute t).2 = 2*(m*m)+1 := by
  suffices ∀ xs : List (Fin m × Fin m),
      ((xs.foldr (fun p g => Gate.both (.read (p.1,false) (p.2,false)) g)
        (.bit true)).execute t).2 = 2*xs.length+1 by
    rw [finish,this,variables_length]
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons,Gate.execute,ih,List.length_cons]
    omega

def decideSAT (φ : List (Clause2 m)) : Cost Bool :=
  let a := layer [] (compile φ)
  let b := pivots (List.finRange m) a.1
  let c := eval b.1 (finish m)
  (c.1,a.2+b.2+c.2)

def satCost (m l : ℕ) :=
  layerCost m (6*l+1)+(1+m*(layerCost m 19+4))+(2*(m*m)+1)*tick m

theorem table_sat (φ : List (Clause2 m)) :
    ((decideSAT φ).1 = true ↔ SAT φ) ∧ (decideSAT φ).2 ≤ satCost m φ.length := by
  obtain ⟨ha,hl,hw⟩ := layer_spec [] (Nat.zero_le _) (compile φ) _ (compile_size φ)
  rw [empty_contents] at ha
  obtain ⟨hb,hl',hw'⟩ := pivots_spec (List.finRange m) _ hl
  rw [ha] at hb
  rw [List.length_finRange] at hw'
  obtain ⟨hc,hu⟩ := eval_spec _ hl'.le (finish m)
  rw [finish_size] at hu
  unfold decideSAT
  dsimp only
  rw [hc,hb]
  exact ⟨solve_correct φ,Nat.add_le_add (Nat.add_le_add hw hw') hu⟩

lemma sat_mono {l k : ℕ} (h : l ≤ k) (m : ℕ) : satCost m l ≤ satCost m k :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)) _)) _) _) _

end PersistentPhylogeny.WordSAT
