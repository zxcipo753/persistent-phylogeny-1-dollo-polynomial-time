module

public import PersistentPhylogeny.QueueLoop

@[expose] public section

/-! The queue result implements exactly the indexed trial interface.
Oracle calls are made once, in the deferred order, after the structural
check. The rejected prefix is included in the query count. -/
namespace PersistentPhylogeny.QueueScan

open Hereditary Decision

variable {m n : ℕ} {F : Rows m} {S : Fin m → Rows n} {Q H : List (Rows n)}
  {c : Cursor m n} {L : Rule (Fin m) n}

lemma check_iff (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n)) (L : Rule (Fin m) n) :
    (checkedClose F S Q.toFinset L).isSome ↔
    ∃ K, Laminar K ∧ Holds S [] (initial F Q) L K := by
  constructor
  · intro ht
    obtain ⟨K,he⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨_,hq,hl,hc⟩ := checked_spec he
    exact ⟨K,hl,by simp,hc,by simp [initial,replies],
      fun d hd => hq d (List.mem_toFinset.mpr hd)⟩
  · rintro ⟨K,hl,_,hc,_,hq⟩
    exact checked_of_closed hl hc (fun d hd => hq d (List.mem_toFinset.mp hd))

lemma final_holds (r : Ready F S H c) (h : c.stack = []) (yes : replies L c.log) :
    Holds S H c L H.toFinset := by
  refine ⟨fun _ hx => List.mem_toFinset.mpr hx,?_,yes,?_⟩
  · exact fun d hd i hi hx => (r.quiet d (List.mem_toFinset.mp hd) i hi hx).elim
  · simp [h]

lemma restore_final (r : Ready F S H c) (hd : Downward F L)
    (cl : Closed F S L H.toFinset) :
    Feasible F S ∅ L ↔ Feasible c.live S ∅ L := by
  refine ⟨fun h => h.mono r.sub Finset.Subset.rfl,?_⟩
  intro w
  obtain ⟨b,hb⟩ := quiet_extension (hd.mono r.sub) w r.lam
    (fun d h => r.quiet d (List.mem_toFinset.mp h))
  have structCl : ∀ a ∈ H.toFinset, ∀ s ∈ F.image S,
      Crosses a s → a ∪ s ∈ H.toFinset ∧ a \ s ∈ H.toFinset := by
    intro a ha s hs hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(cl _ ha i hi hx).1,(cl _ ha i hi hx).2.1⟩
  apply restore hb (fun i => forcedLoss H.toFinset (S i))
  intro i hi hn
  obtain ⟨d,h',hx⟩ := r.retired i hi hn
  have hd' := List.mem_toFinset.mpr h'
  have eq : forcedLoss H.toFinset (S i) = d \ S i := by
    ext x
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ha
      rw [forced_consistent r.lam structCl hi hm hd' hc hx] at he
      exact he
    · exact fun h => Finset.mem_biUnion.mpr ⟨d,Finset.mem_filter.mpr ⟨hd',hx⟩,h⟩
  rw [eq]
  obtain ⟨ha,hb',hy⟩ := cl _ hd' i hi hx
  refine ⟨⟨Finset.sdiff_disjoint,hy⟩,?_,hb'⟩
  have hu : S i ∪ (d \ S i) = d ∪ S i := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  rw [hu]
  exact ha

def answer : Option (List (Rows n) × Cursor m n) → Rows m × Program m n
  | none => (∅,.stop false)
  | some (_,c) => (c.live,checkAll c.log)

def trial (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n)) :=
  answer (execute F S Q).result

lemma correct_answer {o : Option (List (Rows n) × Cursor m n)}
    (h : Correct F S [] (initial F Q) o) :
    Test F (answer o).1 S Q.toFinset (answer o).2 := by
  cases o with
  | none =>
    refine ⟨Finset.empty_subset _,?_,?_⟩
    · intro d _ hn
      have hf : F.Nonempty := by
        by_contra he
        exact hn (fun i hi => (he ⟨i,hi⟩).elim)
      exact (show (∅ : Rows m).card < F.card by rw [Finset.card_empty]; exact Finset.card_pos.mpr hf)
    · intro L _
      have no : ¬ (checkedClose F S Q.toFinset L).isSome := by
        intro hy
        obtain ⟨K,hl,hk⟩ := (check_iff _ _ _ _).mp hy
        exact h L K hl hk
      simp [answer,exec,run,no,LegalLog]
  | some z =>
    obtain ⟨H,c⟩ := z
    obtain ⟨r,hs,he⟩ := (show Ready F S H c ∧ c.stack = [] ∧
      ∀ L K, Laminar K → (Holds S [] (initial F Q) L K ↔ Holds S H c L K) from h)
    have get : ∀ L, replies L c.log → Holds S [] (initial F Q) L H.toFinset :=
      fun L hy => (he L _ r.lam).mpr (final_holds r hs hy)
    change Test F c.live S Q.toFinset (checkAll c.log)
    refine ⟨r.sub,?_,?_⟩
    · intro d hd hn
      have inc := (get (fun _ _ => true) (fun _ _ => rfl)).2.2.2
      apply Finset.card_lt_card
      refine ⟨r.sub,fun hsub => hn ?_⟩
      intro i hi hx
      have hm := inc d (List.mem_toFinset.mp hd) (hx.1.mono Finset.inter_subset_left)
      exact r.quiet d (List.mem_toFinset.mp hm) i (hsub hi) hx
    · intro L hd
      obtain ⟨hlen,hsub,hey⟩ := run_checkAll (Function.uncurry L) c.log
      have ok : (exec L (checkAll c.log)).2 = true ↔ replies L c.log := hey
      refine ⟨(Nat.add_le_add_right hlen _).trans_eq r.size,fun x hx => r.legal x (hsub x hx),
        ok.trans ?_,fun hy => restore_final r hd (get L (ok.mp hy)).2.1⟩
      rw [check_iff]
      constructor
      · exact fun hr => ⟨_,r.lam,get L hr⟩
      · rintro ⟨K,hl,hk⟩
        exact ((he L K hl).mp hk).2.2.1

theorem queue_trial (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n)) :
    Test F (trial F S Q).1 S Q.toFinset (trial F S Q).2 :=
  correct_answer (execute_spec F S Q).1

lemma sharp_bound (hn : 0 < n) (hm : 0 < m) (t : ℕ) (ht : t ≤ 3*m) :
    allowance n m (min t (2*n)) t 0 ≤ 920*n*m*min n m := by
  let h := min n m
  let D := min t (2*n)
  have hh : 0 < h := by unfold h; omega
  have hd : D ≤ 3*h := by unfold D h; omega
  have hp : perPop n D ≤ 222*n*h := by
    have hs := Nat.mul_le_mul hd (show 27+39*n ≤ 66*n by omega)
    have he : 3*h*(66*n) = 198*(n*h) := by ring
    rw [he] at hs
    have := Nat.le_mul_of_pos_right n hh
    unfold perPop
    rw [show 222*n*h = 222*(n*h) by ring]
    omega
  have hq : perScan n m ≤ 84*n*m := by
    have hs := Nat.mul_le_mul_left m (show 44+38*n ≤ 82*n by omega)
    rw [show m*(82*n) = 82*(n*m) by ring] at hs
    have := Nat.le_mul_of_pos_right n hm
    unfold perScan
    rw [show 84*n*m = 84*(n*m) by ring]
    omega
  have ha := Nat.mul_le_mul ht hp
  have hb := Nat.mul_le_mul hd hq
  rw [show 3*m*(222*n*h) = 666*(n*m*h) by ring] at ha
  rw [show 3*h*(84*n*m) = 252*(n*m*h) by ring] at hb
  have hl : 0 < n*m*h := Nat.mul_pos (Nat.mul_pos hn hm) hh
  change 2+t*perPop n D+(D-0)*perScan n m ≤ 920*n*m*h
  rw [Nat.sub_zero,show 920*n*m*h = 920*(n*m*h) by ring]
  omega

/-- Structural work and peak vector-record capacity for a single call.
The query phase reads each selected record at most once. -/
theorem queue_resources (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n))
    (hn : 0 < n) (hm : 0 < m) (hq : Q.length ≤ m) (L : Rule (Fin m) n) (hd : Downward F L) :
    let r := execute F S Q
    let log := exec L (answer r.result).2
    r.work ≤ 920*n*m*min n m ∧ (n+3)*r.peak ≤ 16*n*m ∧
    log.1.length+(answer r.result).1.card ≤ F.card ∧ LegalLog F S log.1 ∧
    (log.2 = true ↔ (checkedClose F S Q.toFinset L).isSome) := by
  obtain ⟨_,hw,hp⟩ := execute_spec F S Q
  obtain ⟨hc,hl,he,_⟩ := (queue_trial F S Q).2.2 L hd
  refine ⟨hw.trans (sharp_bound hn hm _ (by omega)),?_,hc,hl,he⟩
  have hv : (execute F S Q).peak ≤ 4*m := by omega
  exact (Nat.mul_le_mul (show n+3 ≤ 4*n by omega) hv).trans_eq (by ring)

end PersistentPhylogeny.QueueScan
