module

public import PersistentPhylogeny.WordMasks
public import PersistentPhylogeny.Queries

@[expose] public section

/-! One crossing retires one column. The two event vectors are consed
onto the list of requirements. Duplicates need no test or allocation
beyond the same two entries. Check compatibility once, at the end. -/
namespace PersistentPhylogeny.WordMasks

open Hereditary UnitBudget

variable {n m : ℕ}

def clash (d e : Rows n) : Cost (Option Unit) :=
  let h := crosses d e
  (if h.1 then some () else none,h.2+1)

def bad (H : List (Rows n)) :=
  select (fun d => select (clash d) H) H

def consistent (H : List (Rows n)) : Cost Bool :=
  let z := bad H
  (z.1.isNone,z.2+1)

def compatCost (n l : ℕ) := scanCost l (scanCost l (crossCost n+1))+1

lemma consistent_spec (H : List (Rows n)) :
    ((consistent H).1 = true ↔ Laminar H.toFinset) ∧
    (consistent H).2 = compatCost n H.length := by
  have h : ∀ d, (select (clash d) H).2 = scanCost H.length (crossCost n+1) :=
    fun d => select_cost _ _ (fun e => by simp only [clash,crosses_eq]) _
  refine ⟨?_,congrArg Nat.succ (select_cost _ _ h H)⟩
  simp [consistent,bad,select_none,clash,crosses_eq,Laminar]

def hit (F : Rows m) (S : Fin m → Rows n) (d : Rows n) (i : Fin m) :
    Cost (Option (Rows n × Fin m)) :=
  let h := crosses d (S i)
  let a := load F i
  (if a.1 && h.1 then some (d,i) else none,h.2+a.2+3)

def locate (F : Rows m) (S : Fin m → Rows n) (H : List (Rows n)) :=
  select (fun d => select (hit F S d) (List.finRange m)) H

def locateCost (n m l : ℕ) := scanCost l (scanCost m (crossCost n+1+3))

lemma locate_cost (F : Rows m) (S : Fin m → Rows n) (H : List (Rows n)) :
    (locate F S H).2 = locateCost n m H.length := by
  apply select_cost
  intro d
  have h := select_cost (hit F S d) (crossCost n+1+3)
    (fun i => by simp only [hit,crosses_eq,load]) (List.finRange m)
  rwa [List.length_finRange] at h

variable {F : Rows m} {S : Fin m → Rows n} {H : List (Rows n)}
  {L : Rule (Fin m) n} {d : Rows n} {i : Fin m}

lemma located (h : (locate F S H).1 = some (d,i)) :
    d ∈ H ∧ i ∈ F ∧ Crosses d (S i) := by
  obtain ⟨x,hx,he⟩ := select_some _ H _ h
  obtain ⟨j,_,h'⟩ := select_some (hit F S x) (List.finRange m) _ he
  simp only [hit,load,crosses_eq,Bool.and_eq_true,decide_eq_true_eq] at h'
  split at h'
  next hP =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h')
    exact ⟨hx,hP⟩
  next => contradiction

lemma finished (h : (locate F S H).1 = none) :
    ∀ x ∈ H, ∀ j ∈ F, ¬ Crosses x (S j) := by
  intro x hx j hj hc
  have he := (select_none _ _).mp ((select_none _ H).mp h x hx) j (List.mem_finRange j)
  simp [hit,load,crosses_eq,hj,hc] at he

def Extends (F : Rows m) (S : Fin m → Rows n) (H : List (Rows n)) (L : Rule (Fin m) n) : Prop :=
  ∃ K, Laminar K ∧ Closed F S L K ∧ ∀ x ∈ H, x ∈ K

lemma quiet_end (h : (locate F S H).1 = none) :
    Extends F S H L ↔ Laminar H.toFinset := by
  constructor
  · rintro ⟨K,hl,_,hk⟩
    exact hl.mono (fun x hx => hk x (List.mem_toFinset.mp hx))
  · intro hl
    exact ⟨_,hl,fun x hx j hj hc => (finished h x (List.mem_toFinset.mp hx) j hj hc).elim,
      fun _ hx => List.mem_toFinset.mpr hx⟩

lemma force_once (h : (locate F S H).1 = some (d,i)) :
    Extends F S H L ↔ L i (d \ S i) = true ∧
      Extends (F.erase i) S ((d ∪ S i) :: (d \ S i) :: H) L := by
  obtain ⟨hd,hi,hx⟩ := located h
  constructor
  · rintro ⟨K,hl,hc,hk⟩
    obtain ⟨ha,hb,ht⟩ := hc d (hk d hd) i hi hx
    refine ⟨ht,K,hl,fun x hh j hj => hc x hh j (Finset.mem_of_mem_erase hj),?_⟩
    rw [List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨ha,hb,hk⟩
  · rintro ⟨ht,K,hl,hc,hk⟩
    rw [List.forall_mem_cons,List.forall_mem_cons] at hk
    obtain ⟨ha,hb,hk⟩ := hk
    refine ⟨K,hl,?_,hk⟩
    intro x hx' j hj hc'
    by_cases he : j = i
    · subst j
      have eq : S i ∪ (d \ S i) = d ∪ S i := by
        ext y
        simp only [Finset.mem_union,Finset.mem_sdiff]
        tauto
      have hgain : S i ∪ (d \ S i) ∈ K := eq.symm ▸ ha
      obtain ⟨hg,hu⟩ := lemma3_forcing_rule Finset.sdiff_disjoint hc'
        (hl _ hgain _ hx') (hl _ hb _ hx')
      rw [← hg,← hu]
      exact ⟨hgain,hb,ht⟩
    · exact hc x hx' j (Finset.mem_erase.mpr ⟨he,hj⟩) hc'

def closeBits (S : Fin m → Rows n) (g : Graph m) (b : ℕ) :
    ℕ → Rows m → List (Rows n) → Cost Bool
  | 0, _, _ => (false,1)
  | k+1, F, H =>
    let a := locate F S H
    match a.1 with
    | none =>
      let t := consistent H
      (t.1,a.2+t.2+2)
    | some (d,i) =>
      let p := join d (S i)
      let q := diff d (S i)
      let l := allowed g b i q.1
      let z := write F i false
      let r := closeBits S g b k z.1 (p.1::q.1::H)
      (l.1 && r.1,a.2+p.2+q.2+l.2+z.2+r.2+10)

def stageCost (n m l : ℕ) :=
  locateCost n m l + compatCost n l + (2+n*7) + (2+n*8) + capCost n m + 13

lemma scan_mono {a b c d : ℕ} (h : a ≤ b) (h' : c ≤ d) : scanCost a c ≤ scanCost b d :=
  Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_right h' _)) _

set_option maxHeartbeats 800000 in
lemma close_bits_spec (S : Fin m → Rows n) (g : Graph m) (b k : ℕ) (F : Rows m)
    (H : List (Rows n)) (l : ℕ) (hf : F.card < k) (hl : H.length + 2*k ≤ l) :
    ((closeBits S g b k F H).1 = true ↔ Extends F S H (cap n g b)) ∧
    (closeBits S g b k F H).2 ≤ 1 + k*stageCost n m l := by
  induction k generalizing F H with
  | zero => omega
  | succ k ih =>
    have he : H.length ≤ l := by omega
    have hc : (locate F S H).2 ≤ locateCost n m l :=
      (locate_cost F S H).trans_le (scan_mono he le_rfl)
    rw [closeBits]
    dsimp only
    cases ha : (locate F S H).1 with
    | none =>
      obtain ⟨hv,hw⟩ := consistent_spec H
      have hp : (consistent H).2 ≤ compatCost n l :=
        hw.trans_le (Nat.add_le_add_right (scan_mono he (scan_mono he le_rfl)) _)
      refine ⟨hv.trans (quiet_end ha).symm,?_⟩
      change (locate F S H).2 + (consistent H).2 + 2 ≤ _
      rw [Nat.succ_mul]
      unfold stageCost
      omega
    | some z =>
      obtain ⟨d,i⟩ := z
      have hi := (located ha).2.1
      have hlt := Finset.card_erase_lt_of_mem hi
      obtain ⟨hv,hw⟩ := ih (F.erase i) ((d ∪ S i)::(d \ S i)::H) (by omega)
        (by simp only [List.length_cons]; omega)
      dsimp only
      rw [join_eq,diff_eq,allowed_eq,write]
      simp only [Bool.false_eq_true,↓reduceIte]
      constructor
      · rw [Bool.and_eq_true,hv,force_once ha]
      rw [Nat.succ_mul]
      unfold stageCost at hw ⊢
      omega

def check (F : Rows m) (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (a c : Rows n) :=
  closeBits S g b (m+1) F [a,c]

def checkCost (n m : ℕ) := 1+(m+1)*stageCost n m (2+2*(m+1))

theorem mask_closure (F : Rows m) (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (a c : Rows n) :
    ((check F S g b a c).1 = (checkedClose F S {a,c} (cap n g b)).isSome) ∧
    (check F S g b a c).2 ≤ checkCost n m := by
  have hle : F.card ≤ m := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ F)
  obtain ⟨hv,hw⟩ := close_bits_spec S g b (m+1) F [a,c] (2+2*(m+1)) (by omega) le_rfl
  refine ⟨Bool.eq_iff_iff.mpr (hv.trans ?_),hw⟩
  constructor
  · rintro ⟨K,hl,hc,hk⟩
    apply checked_of_closed hl hc
    intro x hx _
    exact hk x (by simpa using hx)
  · intro h
    obtain ⟨K,hK⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,hq,hl,hc⟩ := checked_spec hK
    refine ⟨insert ∅ K,hl.insert (fun _ _ => not_crosses_empty_left _),?_,?_⟩
    · intro x hx i hi hx'
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (not_crosses_empty_left _ hx').elim
      obtain ⟨hg,hu,ht⟩ := hc _ hx i hi hx'
      exact ⟨Finset.mem_insert_of_mem hg,Finset.mem_insert_of_mem hu,ht⟩
    · intro x hx
      by_cases he : x = ∅
      · exact Finset.mem_insert.mpr (Or.inl he)
      exact Finset.mem_insert_of_mem
        (hq x (by simpa using hx) (Finset.nonempty_iff_ne_empty.mpr he))

end PersistentPhylogeny.WordMasks
