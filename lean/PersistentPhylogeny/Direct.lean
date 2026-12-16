module

public import PersistentPhylogeny.DirectOffers
public import PersistentPhylogeny.QueuePlan

@[expose] public section

/-! The continuations are suspended in the oracle nodes. A successful
trial commits to its residual instance. A failure only evaluates the
remaining choices. The prices are computed before any membership query. -/
namespace PersistentPhylogeny.Direct

open Hereditary Decision

variable {m n : ℕ}

abbrev Next (m n : ℕ) := Finset (Fin m) → Program m n

def Solves (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) (t : Program m n) : Prop :=
  ∀ L, Downward F L → CorrectOn F S Q L t ∧ (exec L t).1.length ≤ 3 * F.card

def requirePlan (p : Rows m × Program m n) (cont : Next m n) : Program m n :=
  p.2.bind (fun b => if b then cont p.1 else .stop false)

lemma require_spec (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n)
    (p : Rows m × Program m n) (hp : Test F p.1 S Q p.2)
    (cont : Next m n) (ih : ∀ G ⊆ F, Solves G S ∅ (cont G)) :
    Solves F S Q (requirePlan p cont) := by
  let G := p.1
  let t := p.2
  have spec : Test F G S Q t := hp
  obtain ⟨hg,_,ht⟩ := spec
  let u := cont G
  let k : Bool → Program m n := fun b => if b then u else .stop false
  intro L hd
  obtain ⟨hl,hs,ha,he⟩ := ht L hd
  obtain ⟨⟨hl',hs'⟩,hb⟩ := ih G hg L (hd.mono hg)
  change CorrectOn F S Q L (t.bind k) ∧ (exec L (t.bind k)).1.length ≤ _
  unfold CorrectOn
  rw [show exec L (t.bind k) =
      ((exec L t).1 ++ (exec L (k (exec L t).2)).1, (exec L (k (exec L t).2)).2)
      from run_bind _ _ _]
  cases h : (exec L t).2
  · have hn : ¬ Feasible F S Q L := fun w => Bool.false_ne_true
      (h.symm.trans (ha.mpr ((extension hd S Q).mp w).2))
    change (LegalLog F S ((exec L t).1 ++ []) ∧ (false = true ↔ _)) ∧
      ((exec L t).1 ++ []).length ≤ _
    rw [List.append_nil]
    exact ⟨⟨hs,iff_of_false Bool.false_ne_true hn⟩,by omega⟩
  · have hiff : Feasible G S ∅ L ↔ Feasible F S Q L := by
      rw [extension hd S Q, he h]
      exact (and_iff_left (ha.mp h)).symm
    change (LegalLog F S ((exec L t).1 ++ (exec L u).1) ∧ ((exec L u).2 = true ↔ _)) ∧
      ((exec L t).1 ++ (exec L u).1).length ≤ _
    rw [List.length_append]
    change (exec L u).1.length ≤ 3 * G.card at hb
    exact ⟨⟨hs.append hl' hg,hs'.trans hiff⟩,by omega⟩

variable (F : Finset (Fin m)) (S : Fin m → Rows n) (d : Fin 3 → Rows n)

def price (j : Fin 3) := F.card - (QueueScan.trial F S [d j]).1.card

def race (cont : Next m n) : ℕ → Finset (Fin 3) → Program m n
  | 0, _ => .stop false
  | k+1, E =>
    if h : E.Nonempty then
      let j := cheapest E (price F S d) h
      let p := QueueScan.trial F S [d j]
      p.2.bind (fun b => if b then cont p.1 else race cont k (E.erase j))
    else .stop false

set_option maxHeartbeats 1200000 in
lemma race_spec (cont : Next m n)
    (ih : ∀ G ⊆ F, G.card < F.card → Solves G S ∅ (cont G))
    (cross : ∀ j, ¬ Quiet F S (d j)) (L : Rule (Fin m) n) (hL : Downward F L)
    (k : ℕ) (E : Finset (Fin 3)) (he : E.card = k) (hk : k ≤ 3)
    (spent : ℕ) (hb : spent ≤ (3-k) * F.card)
    (hs : ∀ i ∈ E, spent ≤ (3-k) * price F S d i)
    (cover : Feasible F S ∅ L → ∃ i ∈ E, Feasible F S {d i} L) :
    CorrectOn F S ∅ L (race F S d cont k E) ∧
      spent + (exec L (race F S d cont k E)).1.length ≤ 3 * F.card := by
  induction k generalizing E spent with
  | zero =>
    have hn : ¬ Feasible F S ∅ L := by
      intro hw
      obtain ⟨i,h,_⟩ := cover hw
      rw [Finset.card_eq_zero.mp he] at h
      exact Finset.notMem_empty _ h
    rw [race]
    exact ⟨⟨LegalLog.nil F S,iff_of_false Bool.false_ne_true hn⟩,
      show spent + 0 ≤ 3 * F.card by omega⟩
  | succ k recIH =>
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    let j := cheapest E (price F S d) hne
    obtain ⟨hje,hmin⟩ := cheapest_spec E (price F S d) hne
    let G := (QueueScan.trial F S [d j]).1
    let t := (QueueScan.trial F S [d j]).2
    have spec : Test F G S {d j} t := by
      have e : [d j].toFinset = ({d j} : Family n) := by simp
      exact e ▸ QueueScan.queue_trial F S [d j]
    obtain ⟨hg,ht,hh⟩ := spec
    have hlt := ht _ (Finset.mem_singleton_self _) (cross j)
    have he' : (E.erase j).card = k := by rw [Finset.card_erase_of_mem hje,he]; omega
    have ar : ∀ x, spent ≤ (3-(k+1))*x → price F S d j ≤ x →
        spent + price F S d j ≤ (3-k)*x := by
      intro x hle hpx
      have ha : 3-k = 3-(k+1)+1 := by omega
      rw [ha,Nat.add_mul,Nat.one_mul]
      omega
    have hp : price F S d j ≤ F.card := Nat.sub_le _ _
    have hb' := ar _ hb hp
    have hs' : ∀ a ∈ E.erase j, spent + price F S d j ≤ (3-k)*price F S d a := by
      intro a ha
      have ha' := Finset.mem_of_mem_erase ha
      exact ar _ (hs a ha') (hmin a ha')
    let no := race F S d cont k (E.erase j)
    let branch := fun b : Bool => if b then cont G else no
    obtain ⟨hl,hsafe,ha,hiff⟩ := hh L hL
    have hc : (exec L t).1.length ≤ price F S d j := by
      change (exec L t).1.length ≤ F.card - G.card
      omega
    simp only [race,hne,↓reduceDIte]
    change CorrectOn F S ∅ L (t.bind branch) ∧ spent + (exec L (t.bind branch)).1.length ≤ _
    unfold CorrectOn
    rw [show exec L (t.bind branch) =
      ((exec L t).1 ++ (exec L (branch (exec L t).2)).1,(exec L (branch (exec L t).2)).2)
      from run_bind _ _ _]
    cases h : (exec L t).2
    · have cov : Feasible F S ∅ L → ∃ a ∈ E.erase j, Feasible F S {d a} L := by
        intro w
        obtain ⟨a,hae,hw⟩ := cover w
        have hne' : a ≠ j := by
          intro eq
          subst a
          exact Bool.false_ne_true (h.symm.trans (ha.mpr ((extension hL S _).mp hw).2))
        exact ⟨a,Finset.mem_erase.mpr ⟨hne',hae⟩,hw⟩
      obtain ⟨⟨ha₀,he₀⟩,hb₀⟩ := recIH _ he' (by omega) _ hb' hs' cov
      refine ⟨⟨hsafe.append ha₀ Finset.Subset.rfl,he₀⟩,?_⟩
      change spent + ((exec L t).1 ++ (exec L no).1).length ≤ _
      rw [List.length_append]
      change spent + price F S d j + (exec L no).1.length ≤ _ at hb₀
      omega
    · obtain ⟨⟨ha₁,he₁⟩,hb₁⟩ := ih G hg hlt L (hL.mono hg)
      have ht' := (hs j hje).trans
        (Nat.mul_le_mul_right _ (show 3-(k+1) ≤ 2 by omega))
      refine ⟨⟨hsafe.append ha₁ hg,he₁.trans (hiff h).symm⟩,?_⟩
      change spent + ((exec L t).1 ++ (exec L (cont G)).1).length ≤ _
      rw [List.length_append]
      change spent ≤ 2*(F.card-G.card) at ht'
      omega

def perform (cont : Next m n) : Action m n → Program m n
  | .drop i => cont (F.erase i)
  | .query i W => .ask (i,W \ S i) (fun b =>
      requirePlan (QueueScan.trial (F.erase i) S (if b then [] else [S i])) cont)
  | .choices a b c => race F S (triple a b c) cont 3 Finset.univ

lemma perform_spec (cont : Next m n)
    (ih : ∀ G ⊆ F, G.card < F.card → Solves G S ∅ (cont G))
    (a : Action m n) (good : Good F S a) : Solves F S ∅ (perform F S cont a) := by
  intro L hd
  cases a with
  | drop i =>
    obtain ⟨hi,hq⟩ := good
    have he := Finset.erase_subset i F
    have hlt := Finset.card_erase_lt_of_mem hi
    obtain ⟨⟨ha,hb⟩,hl⟩ := ih _ he hlt L (hd.mono he)
    rw [perform]
    exact ⟨⟨fun x hx => ⟨Finset.mem_of_mem_erase (ha x hx).1,(ha x hx).2⟩,
      hb.trans (quiet_delete hi hd hq).symm⟩,by omega⟩
  | query i W =>
    obtain ⟨hi,hs,hne,hw,hc⟩ := good
    have he := Finset.erase_subset i F
    have hlt := Finset.card_erase_lt_of_mem hi
    let b := L i (W \ S i)
    let Q : Family n := if b then ∅ else {S i}
    have sub : ∀ G ⊆ F.erase i, Solves G S ∅ (cont G) := fun G hg =>
      ih G (Finset.Subset.trans hg he) ((Finset.card_le_card hg).trans_lt hlt)
    let xs := if b then [] else [S i]
    let p := QueueScan.trial (F.erase i) S xs
    have e : xs.toFinset = Q := by cases hb : b <;> simp [xs,Q,hb]
    have htest : Test (F.erase i) p.1 S Q p.2 := e ▸ QueueScan.queue_trial (F.erase i) S xs
    obtain ⟨⟨ha,hb⟩,hl⟩ := require_spec _ S Q p htest cont sub L (hd.mono he)
    let t := requirePlan p cont
    change (LegalLog F S ((i,W \ S i) :: (exec L t).1) ∧
      ((exec L t).2 = true ↔ _)) ∧ ((i,W \ S i) :: (exec L t).1).length ≤ _
    refine ⟨⟨?_,hb.trans (complement_delete hi hd hs hne hw hc).symm⟩,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hi,Finset.sdiff_disjoint⟩
      · exact ⟨Finset.mem_of_mem_erase (ha x hx).1,(ha x hx).2⟩
    · rw [List.length_cons]
      change (exec L t).1.length ≤ _ at hl
      omega
  | choices a b c =>
    change Offers F S {a,b,c} at good
    have cross : ∀ j, ¬ Quiet F S (triple a b c j) := by
      intro j
      apply good.2.1
      unfold triple
      split_ifs <;> simp
    have cover : Feasible F S ∅ L → ∃ i ∈ (Finset.univ : Finset (Fin 3)),
        Feasible F S {triple a b c i} L := by
      intro h
      obtain ⟨d,hd',hf⟩ := good.2.2 L hd h
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd'
      rcases hd' with rfl | rfl | rfl
      · exact ⟨0,Finset.mem_univ _,hf⟩
      · exact ⟨1,Finset.mem_univ _,hf⟩
      · exact ⟨2,Finset.mem_univ _,hf⟩
    simpa only [perform,Nat.zero_add] using
      race_spec F S (triple a b c) cont ih cross L hd 3 Finset.univ
        (by simp) le_rfl 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _) cover

def solveStep (cont : Next m n) (G : Finset (Fin m)) : Program m n :=
  if h : G.Nonempty then perform G S cont (choose G S h) else .stop true

def solve (k : ℕ) : Next m n :=
  Nat.rec (motive := fun _ => Next m n) (fun _ => .stop false) (fun _ => solveStep S) k

lemma solve_spec (k : ℕ) (hk : F.card < k) : Solves F S ∅ (solve S k F) := by
  induction k generalizing F with
  | zero => omega
  | succ k ih =>
    change Solves F S ∅ (solveStep S (solve S k) F)
    unfold solveStep
    split
    next h =>
      exact perform_spec F S _ (fun G _ hlt => ih G (by omega)) _ (direct_offers F S h)
    next h =>
      have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst F
      intro L _
      have ok : Feasible ∅ S ∅ L := by
        refine ⟨fun _ => ∅,by simp,?_⟩
        simpa [events] using (laminar_empty (α := Fin n))
      exact ⟨⟨LegalLog.nil ∅ S,iff_of_true rfl ok⟩,Nat.zero_le _⟩

def withList (xs : List (Rows n)) : Program m n :=
  requirePlan (QueueScan.trial F S xs) (solve S (F.card+1))

lemma withList_spec (xs : List (Rows n)) : Solves F S xs.toFinset (withList F S xs) :=
  require_spec F S _ _ (QueueScan.queue_trial F S xs) _ (fun G hg =>
    solve_spec G S (F.card+1) (Nat.lt_succ_of_le (Finset.card_le_card hg)))

def program (Q : Family n) : Program m n := requirePlan (plan F S Q) (solve S (F.card+1))

theorem direct_solver (Q : Family n) (L : Rule (Fin m) n) (hd : Downward F L) :
    LegalLog F S (exec L (program F S Q)).1 ∧
    ((exec L (program F S Q)).2 = true ↔ Feasible F S Q L) ∧
    (exec L (program F S Q)).1.length ≤ 3 * F.card := by
  have h : Solves F S Q (program F S Q) := require_spec F S Q _ (plan_spec F S Q) _ (fun G hg =>
    solve_spec G S (F.card+1) (Nat.lt_succ_of_le (Finset.card_le_card hg)))
  obtain ⟨⟨ha,hb⟩,hc⟩ := h L hd
  exact ⟨ha,hb,hc⟩

end PersistentPhylogeny.Direct
