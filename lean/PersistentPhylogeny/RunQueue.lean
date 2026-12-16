module

public import PersistentPhylogeny.RunState

@[expose] public section

/-! A trial is a sequence of paid blocks. An update block (n) tests
and installs one vector. A scan (n+m) fills the crossing flags once,
then each set bit pays n for removal, two vectors and a query slot.
The actual queries are deferred to the end of this structural job. -/
namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ}

structure Job (n m : ℕ) where
  out : Option (Store n m)
  ticks : ℕ
  qs : List (Query m n)

def bill (w : ℕ) (q : List (Query m n)) (a : Job n m) : Job n m :=
  ⟨a.out,w+a.ticks,q++a.qs⟩

def reject (n m w : ℕ) : Job n m := ⟨none,w,[]⟩

def crossed (M : Bank n m) (s : Store n m) (d : Rows n) :=
  s.live.filter fun i => Crosses d (support M i)

def after (M : Bank n m) (s : Store n m) (d : Rows n) : Store n m :=
  ⟨insert d s.H,s.live \ crossed M s d⟩

def ids (F : Rows m) := (List.finRange m).filter (fun i => decide (i ∈ F))

lemma ids_mem (F : Rows m) (i : Fin m) : i ∈ ids F ↔ i ∈ F := by
  simp [ids]

lemma ids_length (F : Rows m) : (ids F).length = F.card := by
  have h : (ids F).toFinset = F := by ext i; rw [List.mem_toFinset,ids_mem]
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)).symm.trans
    (congrArg Finset.card h)

def push (M : Bank n m) (d : Rows n) (F : Rows m) :=
  ((ids F).map (fun i => d ∪ support M i)) ++ ((ids F).map (fun i => d \ support M i))

def ask (M : Bank n m) (d : Rows n) (F : Rows m) : List (Query m n) :=
  (ids F).map fun i => (i,d \ support M i)

def Fits (s : Store n m) (d : Rows n) := ∀ x ∈ s.H, ¬ Crosses d x

instance fitsDec (s : Store n m) (d : Rows n) : Decidable (Fits s d) := by
  unfold Fits
  infer_instance

def queue (M : Bank n m) : ℕ → Store n m → List (Rows n) → Job n m
  | _, s, [] => ⟨some s,0,[]⟩
  | 0, _, _::_ => reject n m 0
  | k+1, s, d::ds =>
    if d ∈ s.H then bill n [] (queue M k s ds)
    else if Fits s d then
      let F := crossed M s d
      bill (n+(n+m)+n*F.card) (ask M d F)
        (queue M k (after M s d) (push M d F ++ ds))
    else reject n m n

def launch (M : Bank n m) (s : Store n m) (ds : List (Rows n)) :=
  bill (n+m) [] (queue M (ds.length+2*s.live.card) s ds)

def completeJob (L : Rule (Fin m) n) (j : Job n m) :=
  if j.qs.all (Function.uncurry L) then j.out else none

def Forced (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (ds : List (Rows n)) :=
  Feasible s.live (support M) (s.H ∪ ds.toFinset) L

def Keeps (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (ds : List (Rows n)) (t : Store n m) :=
  Base M t ∧ Extends M L s t ∧ ds.toFinset ⊆ t.H

def reserve (s : Store n m) := (n+m)*(limit n m-s.H.card) + (3*n)*s.live.card

variable {M : Bank n m} {s t : Store n m} {d : Rows n} {ds : List (Rows n)}
  {L : Rule (Fin m) n}

lemma crossed_le (M : Bank n m) (s : Store n m) (d : Rows n) :
    crossed M s d ⊆ s.live := Finset.filter_subset _ _

lemma counts (M : Bank n m) (s : Store n m) (d : Rows n) :
    (after M s d).live.card+(crossed M s d).card = s.live.card ∧
    (push M d (crossed M s d) ++ ds).length = 2*(crossed M s d).card+ds.length ∧
    (ask M d (crossed M s d)).length = (crossed M s d).card := by
  have h := Finset.card_le_card (crossed_le M s d)
  simp only [after,Finset.card_sdiff_of_subset (crossed_le M s d),push,ask,
    List.length_append,List.length_map,ids_length]
  exact ⟨by omega, by omega, trivial⟩

lemma next_base (hs : Base M s) (h : Saturated M d) (ok : Fits s d) :
    Base M (after M s d) := by
  refine ⟨hs.lam.insert ok,Finset.mem_insert_of_mem hs.zero,
    Finset.mem_insert_of_mem hs.top,?_,?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact h
    · exact hs.sat a ha
  · intro a ha i hi
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hi
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact fun hx => hn (Finset.mem_filter.mpr ⟨hm,hx⟩)
    · exact hs.quiet _ ha i hm

lemma stack_mem (M : Bank n m) (d : Rows n) (F : Rows m)
    (ds : List (Rows n)) (x : Rows n) :
    x ∈ (push M d F ++ ds).toFinset ↔
      (∃ i ∈ F, d ∪ support M i = x) ∨ (∃ i ∈ F, d \ support M i = x) ∨ x ∈ ds.toFinset := by
  simp only [List.mem_toFinset,List.mem_append,push,List.mem_map,ids_mem,or_assoc]

lemma ask_mem (M : Bank n m) (d : Rows n) (F : Rows m) (q : Query m n) :
    q ∈ ask M d F ↔ ∃ i ∈ F, (i,d \ support M i) = q := by
  simp only [ask,List.mem_map,ids_mem]

lemma forward_queue (a : Forced M L s (d::ds)) :
    Fits s d ∧ QueueScan.replies L (ask M d (crossed M s d)) ∧
    Forced M L (after M s d) (push M d (crossed M s d) ++ ds) := by
  obtain ⟨B,w⟩ := a
  let Q := s.H ∪ (d::ds).toFinset
  have dh : d ∈ events s.live (support M) B Q :=
    mem_req (Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self))
  have hp := fun i (hi : i ∈ crossed M s d) =>
    w.closed _ dh i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  refine ⟨fun x hx => w.2 _ dh x (mem_req (Finset.mem_union_left _ hx)),?_,
    B,fun i hi => w.1 i (Finset.mem_sdiff.mp hi).1,w.2.mono (events_le ?_
      (fun _ hi => mem_gain (Finset.mem_sdiff.mp hi).1)
      (fun _ hi => mem_loss (Finset.mem_sdiff.mp hi).1))⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := (ask_mem _ _ _ _).mp hq
    exact (hp i hi).2.2
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact dh
      · exact mem_req (Finset.mem_union_left _ hx)
    · rcases (stack_mem _ _ _ _ _).mp hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | hx
      · exact (hp i hi).1
      · exact (hp i hi).2.1
      · exact mem_req (Finset.mem_union_right _ (List.mem_toFinset.mpr
          (List.mem_cons_of_mem d (List.mem_toFinset.mp hx))))

lemma backward_queue (a : QueueScan.replies L (ask M d (crossed M s d)))
    (b : Keeps M L (after M s d) (push M d (crossed M s d) ++ ds) t) :
    Keeps M L s (d::ds) t := by
  obtain ⟨ht,⟨sub,ls,saved⟩,stack⟩ := b
  refine ⟨ht,⟨fun _ h => sub (Finset.mem_insert_of_mem h),
    Finset.Subset.trans ls Finset.sdiff_subset,?_⟩,?_⟩
  · intro i hi hn
    by_cases h : i ∈ crossed M s d
    · refine ⟨d \ support M i,stack ((stack_mem _ _ _ _ _).mpr
        (Or.inr (Or.inl ⟨i,h,rfl⟩))),?_,Finset.sdiff_disjoint,
        a _ ((ask_mem _ _ _ _).mpr ⟨i,h,rfl⟩)⟩
      have he : support M i ∪ (d \ support M i) = d ∪ support M i := by
        ext x
        simp only [Finset.mem_union,Finset.mem_sdiff]
        tauto
      rw [he]
      exact stack ((stack_mem _ _ _ _ _).mpr (Or.inl ⟨i,h,rfl⟩))
    · exact saved i (Finset.mem_sdiff.mpr ⟨hi,h⟩) hn
  · intro x hx
    rw [List.toFinset_cons] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact sub (Finset.mem_insert_self _ _)
    · exact stack ((stack_mem _ _ _ _ _).mpr (Or.inr (Or.inr hx)))

structure Paid (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (ds : List (Rows n)) (j : Job n m) : Prop where
  legal : LegalLog s.live (support M) j.qs
  credits : n*j.qs.length ≤ j.ticks
  bound : j.ticks ≤ n*ds.length+reserve s
  success : ∀ t, completeJob L j = some t →
    Keeps M L s ds t ∧ j.ticks+reserve t = n*ds.length+reserve s
  failure : completeJob L j = none → ¬ Forced M L s ds

lemma finish_bill (L : Rule (Fin m) n) (w : ℕ) (qs : List (Query m n)) (j : Job n m) :
    completeJob L (bill w qs j) =
      if qs.all (Function.uncurry L) then completeJob L j else none := by
  simp only [completeJob,bill,List.all_append,Bool.and_eq_true]
  split_ifs <;> simp_all

lemma fresh_balance (hn : 0 < n) (hm : 0 < m) (sm : Small M)
    (h : Base M (after M s d)) (hd : d ∉ s.H) (ds : List (Rows n)) :
    n+(n+m)+n*(crossed M s d).card +
      (n*(push M d (crossed M s d) ++ ds).length+reserve (after M s d)) =
    n*(d::ds).length+reserve s := by
  obtain ⟨hc,hl,_⟩ := counts (ds := ds) M s d
  have he : (after M s d).H.card = s.H.card+1 := Finset.card_insert_of_notMem hd
  have hb := Base.bound sm hn hm h
  have eq : limit n m-s.H.card = limit n m-(after M s d).H.card+1 := by omega
  unfold reserve
  rw [eq,hl,List.length_cons,← hc]
  ring

set_option maxHeartbeats 1200000 in
lemma queue_paid (hn : 0 < n) (hm : 0 < m) (sm : Small M) (L : Rule (Fin m) n)
    (k : ℕ) (s : Store n m) (ds : List (Rows n)) (hs : Base M s)
    (sat : ∀ a ∈ ds, Saturated M a) (hk : ds.length+2*s.live.card ≤ k) :
    Paid M L s ds (queue M k s ds) := by
  induction k generalizing s ds with
  | zero =>
    have e : ds = [] := by
      cases ds with
      | nil => rfl
      | cons => rw [List.length_cons] at hk; omega
    subst ds
    exact ⟨LegalLog.nil _ _,by simp [queue],Nat.zero_le _,by
      intro t ht
      change some s = some t at ht
      obtain rfl := Option.some.inj ht
      exact ⟨⟨hs,unchanged _ _ _,by simp⟩,by simp [queue]⟩,by intro e; change some s = none at e; contradiction⟩
  | succ k ih =>
    cases ds with
    | nil =>
      exact ⟨LegalLog.nil _ _,by simp [queue],Nat.zero_le _,by
        intro t ht
        change some s = some t at ht
        obtain rfl := Option.some.inj ht
        exact ⟨⟨hs,unchanged _ _ _,by simp⟩,by simp [queue]⟩,by intro e; change some s = none at e; contradiction⟩
    | cons d ds =>
      obtain ⟨sd,st⟩ := List.forall_mem_cons.mp sat
      rw [queue]
      split
      next hd =>
        have p := ih s ds hs st (by rw [List.length_cons] at hk; omega)
        have e : s.H ∪ (d::ds).toFinset = s.H ∪ ds.toFinset := by
          ext x
          simp only [List.toFinset_cons,Finset.mem_union,Finset.mem_insert]
          exact ⟨fun h => h.elim Or.inl (fun z => z.elim (fun eq => Or.inl (eq.symm ▸ hd))
            Or.inr),fun h => h.imp_right Or.inr⟩
        refine ⟨p.legal,?_,?_,?_,?_⟩
        · exact p.credits.trans (Nat.le_add_left _ _)
        · simp only [bill,List.length_cons,Nat.mul_succ]
          have := p.bound
          omega
        · intro t ht
          obtain ⟨⟨v,a,b⟩,c⟩ := p.success t ht
          refine ⟨⟨v,a,?_⟩,?_⟩
          · rw [List.toFinset_cons]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact a.1 hd
            · exact b hx
          · simp only [bill,List.length_cons,Nat.mul_succ]
            omega
        · intro h
          unfold Forced
          rw [e]
          exact p.failure h
      next hd =>
        split
        next ok =>
          let F := crossed M s d
          let r := after M s d
          let xs := push M d F ++ ds
          have hr := next_base hs sd ok
          obtain ⟨hc,hl,ha⟩ := counts (ds := ds) M s d
          have sat' : ∀ a ∈ xs, Saturated M a := by
            intro a ha'
            rcases (stack_mem _ _ _ _ _).mp (List.mem_toFinset.mpr ha') with
              ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ | h
            · exact sd.union (column M i)
            · exact sd.diff (column M i)
            · exact st _ (List.mem_toFinset.mp h)
          have hk' : xs.length+2*r.live.card ≤ k := by
            change (push M d (crossed M s d) ++ ds).length+2*(after M s d).live.card ≤ k
            rw [List.length_cons] at hk
            omega
          have p := ih r xs hr sat' hk'
          have eq := fresh_balance hn hm sm hr hd ds
          have lg : LegalLog s.live (support M) (ask M d F) := by
            intro q hq
            obtain ⟨i,hi,rfl⟩ := (ask_mem _ _ _ _).mp hq
            exact ⟨crossed_le M s d hi,Finset.sdiff_disjoint⟩
          let j := queue M k r xs
          let w := n+(n+m)+n*F.card
          change Paid M L s (d::ds) (bill w (ask M d F) j)
          change w+(n*xs.length+reserve r) = _ at eq
          refine ⟨lg.append p.legal Finset.sdiff_subset,?_,?_,?_,?_⟩
          · change n*((ask M d F) ++ j.qs).length ≤ w+j.ticks
            rw [List.length_append,Nat.mul_add,show (ask M d F).length = F.card from ha]
            exact Nat.add_le_add (Nat.le_add_left _ _) p.credits
          · exact (Nat.add_le_add_left p.bound w).trans_eq eq
          · intro t ht
            rw [finish_bill] at ht
            split at ht
            next hy =>
              obtain ⟨a,b⟩ := p.success _ ht
              refine ⟨backward_queue (List.all_eq_true.mp hy) a,?_⟩
              change w+j.ticks+reserve t = _
              rw [Nat.add_assoc,show j.ticks+reserve t = _ from b,eq]
            next => contradiction
          · intro e h
            obtain ⟨_,yes,hf⟩ := forward_queue h
            have hy : (ask M d F).all (Function.uncurry L) = true := List.all_eq_true.mpr yes
            simp only [finish_bill,hy,↓reduceIte] at e
            exact p.failure e hf
        next no =>
          refine ⟨LegalLog.nil _ _,by simp [reject],?_,?_,?_⟩
          · change n ≤ _
            rw [List.length_cons,Nat.mul_succ]
            omega
          · intro t h
            change none = some t at h
            contradiction
          · exact fun _ h => no (forward_queue h).1

end PersistentPhylogeny.Run
