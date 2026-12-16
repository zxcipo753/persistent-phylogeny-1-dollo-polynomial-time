module

public import PersistentPhylogeny.Offers

@[expose] public section

namespace PersistentPhylogeny.Decision

variable {X Y Z : Type}

def bind (k : Y → Decision X Z) : Decision X Y → Decision X Z
  | .stop y => k y
  | .ask x cont => .ask x (fun b => bind k (cont b))

lemma run_bind (f : X → Bool) (t : Decision X Y) (k : Y → Decision X Z) :
    run f (bind k t) =
      ((run f t).1 ++ (run f (k (run f t).2)).1, (run f (k (run f t).2)).2) := by
  induction t with
  | stop => rfl
  | ask x cont ih => simp only [run, bind, ih, List.cons_append]

def checkAll : List X → Decision X Bool
  | [] => .stop true
  | x :: xs => .ask x (fun b => if b then checkAll xs else .stop false)

lemma run_checkAll (f : X → Bool) (xs : List X) :
    (run f (checkAll xs)).1.length ≤ xs.length ∧
    (∀ x ∈ (run f (checkAll xs)).1, x ∈ xs) ∧
    ((run f (checkAll xs)).2 = true ↔ ∀ x ∈ xs, f x = true) := by
  induction xs with
  | nil => simp [checkAll, run]
  | cons x xs ih =>
    cases hx : f x
    · simp [checkAll, run, hx]
    · simp only [checkAll, run, hx, ↓reduceIte, List.length_cons, List.forall_mem_cons]
      refine ⟨Nat.succ_le_succ ih.1, ⟨List.mem_cons_self,
        fun a ha => List.mem_cons_of_mem _ (ih.2.1 a ha)⟩,?_⟩
      exact ih.2.2.trans (and_iff_right trivial).symm

end PersistentPhylogeny.Decision

namespace PersistentPhylogeny.Hereditary

open Decision

abbrev Query (m n : ℕ) := Fin m × Rows n
abbrev Program (m n : ℕ) := Decision (Query m n) Bool

variable {n m : ℕ} {F G : Finset (Fin m)} {S : Fin m → Rows n}
  {H Q : Family n} {L : Rule (Fin m) n}

def exec (L : Rule (Fin m) n) (t : Program m n) := run (Function.uncurry L) t

def LegalLog (F : Finset (Fin m)) (S : Fin m → Rows n) (xs : List (Query m n)) : Prop :=
  ∀ x ∈ xs, x.1 ∈ F ∧ Disjoint x.2 (S x.1)

lemma LegalLog.append {xs ys : List (Query m n)} (a : LegalLog F S xs)
    (b : LegalLog G S ys) (h : G ⊆ F) : LegalLog F S (xs ++ ys) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact a x hx
  · exact ⟨h (b x hx).1,(b x hx).2⟩

lemma LegalLog.nil (F : Finset (Fin m)) (S : Fin m → Rows n) : LegalLog F S [] := by
  intro x hx
  simp at hx

lemma Downward.mono (h : Downward F L) (hs : G ⊆ F) : Downward G L :=
  fun i hi => h i (hs hi)

/-- Restoring all retired columns is a simultaneous operation. -/
lemma restore {b : Fin m → Rows n}
    (h : Witness G S H L b) (a : Fin m → Rows n)
    (ha : ∀ i ∈ F, i ∉ G → (Disjoint (a i) (S i) ∧ L i (a i) = true) ∧
      S i ∪ a i ∈ H ∧ a i ∈ H) : Feasible F S ∅ L := by
  let B := fun i => if i ∈ G then b i else a i
  refine ⟨B, ?_, h.2.mono (events_le (Finset.empty_subset _) ?_ ?_)⟩
  · intro i hi
    by_cases he : i ∈ G
    · rw [show B i = b i by simp [B,he]]
      exact h.1 i he
    · rw [show B i = a i by simp [B,he]]
      exact (ha i hi he).1
  · intro i hi
    by_cases he : i ∈ G
    · rw [show B i = b i by simp [B,he]]
      exact mem_gain he
    · rw [show B i = a i by simp [B,he]]
      exact mem_req (ha i hi he).2.1
  · intro i hi
    by_cases he : i ∈ G
    · rw [show B i = b i by simp [B,he]]
      exact mem_loss he
    · rw [show B i = a i by simp [B,he]]
      exact mem_req (ha i hi he).2.2

def Test (F G : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) (t : Program m n) : Prop :=
  G ⊆ F ∧ (∀ d ∈ Q, ¬ Quiet F S d → G.card < F.card) ∧
  ∀ L, Downward F L →
    (exec L t).1.length + G.card ≤ F.card ∧ LegalLog F S (exec L t).1 ∧
    ((exec L t).2 = true ↔ (checkedClose F S Q L).isSome) ∧
    ((exec L t).2 = true → (Feasible F S ∅ L ↔ Feasible G S ∅ L))

lemma forced_consistent (hl : Laminar H)
    (hc : ∀ d ∈ H, ∀ s ∈ F.image S, Crosses d s → d ∪ s ∈ H ∧ d \ s ∈ H)
    {i : Fin m} (hi : i ∈ F) {a d : Rows n} (ha : a ∈ H) (hd : d ∈ H)
    (hxa : Crosses a (S i)) (hxd : Crosses d (S i)) : a \ S i = d \ S i := by
  have h := hc _ ha _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩) hxa
  have he : S i ∪ (a \ S i) = a ∪ S i := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  exact (lemma3_forcing_rule Finset.sdiff_disjoint hxd
    (by rw [he]; exact hl _ h.1 _ hd) (hl _ h.2 _ hd)).2

def ordered (F : Finset (Fin m)) :=
  (List.finRange m).filter (fun i => decide (i ∈ F))

lemma mem_ordered (F : Finset (Fin m)) (i : Fin m) : i ∈ ordered F ↔ i ∈ F := by
  simp [ordered]

lemma ordered_length (F : Finset (Fin m)) : (ordered F).length = F.card := by
  have he : (ordered F).toFinset = F := by ext i; rw [List.mem_toFinset,mem_ordered]
  have hn : (ordered F).Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hn,he]

/-- All crossing clades force the same difference. Accumulation avoids
selecting an arbitrary witness from an unordered family. -/
def forcedLoss (H : Family n) (s : Rows n) : Rows n :=
  (H.filter (fun d => Crosses d s)).biUnion (fun d => d \ s)

def plan (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) :
    Finset (Fin m) × Program m n :=
  match close (F.image S) Q with
  | none => (∅,.stop false)
  | some H =>
    let G := F.filter (fun i => ∀ d ∈ H, ¬ Crosses d (S i))
    (G,checkAll ((ordered (F \ G)).map (fun i => (i,forcedLoss H (S i)))))

theorem plan_spec (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) :
    Test F (plan F S Q).1 S Q (plan F S Q).2 := by
  unfold plan
  cases he : close (F.image S) Q with
  | none =>
    refine ⟨Finset.empty_subset _, ?_, ?_⟩
    · intro d _ h
      by_contra h'
      apply h
      intro i hi
      have hh := Finset.card_pos.mpr (show F.Nonempty from ⟨i,hi⟩)
      simp only [Finset.card_empty] at h'
      omega
    · intro L _
      simp [exec, run, LegalLog, checkedClose, he]
  | some H =>
    obtain ⟨hq,hl,_,hc⟩ := close_some_spec he
    let G := F.filter (fun i => ∀ d ∈ H, ¬ Crosses d (S i))
    have hg : G ⊆ F := Finset.filter_subset _ _
    have ex : ∀ i ∈ F \ G, ∃ d ∈ H, Crosses d (S i) := by
      intro i hi
      obtain ⟨hfi,hgi⟩ := Finset.mem_sdiff.mp hi
      by_contra h
      exact hgi (Finset.mem_filter.mpr ⟨hfi,fun d hd hx => h ⟨d,hd,hx⟩⟩)
    let a := fun i => forcedLoss H (S i)
    have unique : ∀ i ∈ F, ∀ d ∈ H, Crosses d (S i) → a i = d \ S i := by
      intro i hi d hd hx
      ext x
      constructor
      · intro h
        obtain ⟨c,hc',hxc⟩ := Finset.mem_biUnion.mp h
        obtain ⟨ch,cx⟩ := Finset.mem_filter.mp hc'
        rw [forced_consistent hl hc hi ch hd cx hx] at hxc
        exact hxc
      · exact fun h => Finset.mem_biUnion.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,hx⟩,h⟩
    let xs := (ordered (F \ G)).map (fun i => (i,a i))
    change Test F G S Q (checkAll xs)
    refine ⟨hg, ?_, ?_⟩
    · intro d hdq hh
      apply Finset.card_lt_card
      refine ⟨hg,fun h => hh ?_⟩
      intro i hi hx
      have hn := hx.1.mono Finset.inter_subset_left
      exact (Finset.mem_filter.mp (h hi)).2 d (hq d hdq hn) hx
    intro L hdown
    obtain ⟨hlen,hsub,hans⟩ := run_checkAll (Function.uncurry L) xs
    have ok : (exec L (checkAll xs)).2 = true ↔ ∀ i ∈ F \ G, L i (a i) = true := by
      rw [exec, hans]
      constructor
      · intro h i hi
        exact h (i, a i) (List.mem_map.mpr ⟨i, (mem_ordered _ _).mpr hi, rfl⟩)
      · intro h x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact h i ((mem_ordered _ _).mp hi)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hcard : xs.length = (F \ G).card := by simp [xs,ordered_length]
      rw [hcard] at hlen
      exact (Nat.add_le_add_right hlen _).trans (le_of_eq (Finset.card_sdiff_add_card_eq_card hg))
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (hsub x hx)
      have h := (mem_ordered _ _).mp hi
      obtain ⟨d,hd,hx⟩ := ex i h
      have hf := (Finset.mem_sdiff.mp h).1
      change i ∈ F ∧ Disjoint (a i) (S i)
      rw [unique i hf d hd hx]
      exact ⟨hf,Finset.sdiff_disjoint⟩
    · rw [ok]
      constructor
      · intro ht
        have cl : Closed F S L H := by
          intro d hd' i hi hx
          have hmem : i ∈ F \ G := Finset.mem_sdiff.mpr
            ⟨hi,fun h => (Finset.mem_filter.mp h).2 d hd' hx⟩
          have eq := unique i hi d hd' hx
          have h' := hc _ hd' _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩) hx
          exact ⟨h'.1,h'.2,eq ▸ ht i hmem⟩
        exact checked_of_closed hl cl hq
      · intro ht
        obtain ⟨K,hk⟩ := Option.isSome_iff_exists.mp ht
        obtain ⟨he',_,_,cl⟩ := checked_spec hk
        have e := Option.some_injective _ (he'.symm.trans he)
        subst K
        intro i hi
        obtain ⟨d,hd,hx⟩ := ex i hi
        have hf := (Finset.mem_sdiff.mp hi).1
        rw [unique i hf d hd hx]
        exact (cl d hd i hf hx).2.2
    · intro ht
      refine ⟨fun w => w.mono hg Finset.Subset.rfl, ?_⟩
      intro w
      obtain ⟨b,hb⟩ := quiet_extension (hdown.mono hg) w hl
        (fun d hd' i hi => (Finset.mem_filter.mp hi).2 d hd')
      apply restore hb a
      intro i hi hgi
      have hmem := Finset.mem_sdiff.mpr ⟨hi,hgi⟩
      obtain ⟨d,hd,hx⟩ := ex i hmem
      have h' := hc _ hd _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩) hx
      have ha := ok.mp ht i hmem
      rw [unique i hi d hd hx] at ha ⊢
      refine ⟨⟨Finset.sdiff_disjoint,ha⟩,?_,h'.2⟩
      have eq : S i ∪ (d \ S i) = d ∪ S i := by
        ext x
        simp only [Finset.mem_union,Finset.mem_sdiff]
        tauto
      rw [eq]
      exact h'.1

lemma build_test (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) :
    ∃ G t, Test F G S Q t :=
  ⟨_,_,plan_spec F S Q⟩

def CorrectOn (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n)
    (L : Rule (Fin m) n) (t : Program m n) : Prop :=
  LegalLog F S (exec L t).1 ∧ ((exec L t).2 = true ↔ Feasible F S Q L)

def Solver (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) : Prop :=
  ∃ t, ∀ L, Downward F L → CorrectOn F S Q L t ∧ (exec L t).1.length ≤ 4 * F.card

/-- First check all losses forced by the seeds, then work solely on live columns. -/
lemma prescribed (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n)
    (ih : ∀ G ⊆ F, Solver G S ∅) : Solver F S Q := by
  obtain ⟨G,t,hg,_,ht⟩ := build_test F S Q
  obtain ⟨u,hu⟩ := ih G hg
  let k : Bool → Program m n := fun b => if b then u else .stop false
  refine ⟨t.bind k, ?_⟩
  intro L hd
  obtain ⟨hl,hs,ha,he⟩ := ht L hd
  obtain ⟨⟨hl',hs'⟩,hb⟩ := hu L (hd.mono hg)
  unfold CorrectOn
  rw [show exec L (t.bind k) =
      ((exec L t).1 ++ (exec L (k (exec L t).2)).1, (exec L (k (exec L t).2)).2)
      from run_bind _ _ _]
  cases h : (exec L t).2
  · have hn : ¬ Feasible F S Q L := fun w => Bool.false_ne_true
      (h.symm.trans (ha.mpr ((extension hd S Q).mp w).2))
    simp only [k, Bool.false_eq_true, ↓reduceIte]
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
    exact ⟨⟨hs.append hl' hg,hs'.trans hiff⟩,by omega⟩

/-- The length of each failed trace is bounded by the number of columns
retired by the first successful trial. The invariant reserves a share of
that number for each previously attempted seed. -/
lemma trials (F : Finset (Fin m)) (S : Fin m → Rows n)
    (ih : ∀ G ⊆ F, G.card < F.card → Solver G S ∅)
    (D : Family n) (hd : Offers F S D) : Solver F S ∅ := by
  classical
  have aux : ∀ d : Rows n, ∃ z : Finset (Fin m) × Program m n, Test F z.1 S {d} z.2 := by
    intro d
    obtain ⟨G,t,h⟩ := build_test F S {d}
    exact ⟨(G,t),h⟩
  let plans := fun d => Classical.choose (aux d)
  let live := fun d => (plans d).1
  let prog := fun d => (plans d).2
  let price := fun d => F.card - (live d).card
  have spec : ∀ d, Test F (live d) S {d} (prog d) := fun d => Classical.choose_spec (aux d)
  have go : ∀ (k : ℕ) (E : Family n), E ⊆ D → E.card = k → k ≤ 3 →
      ∀ spent : ℕ, spent ≤ (3-k) * F.card → (∀ d ∈ E, spent ≤ (3-k) * price d) →
      ∃ t, ∀ L, Downward F L → (Feasible F S ∅ L → ∃ d ∈ E, Feasible F S {d} L) →
        CorrectOn F S ∅ L t ∧ spent + (exec L t).1.length ≤ 4 * F.card := by
    intro k
    induction k with
    | zero =>
      intro E _ he _ spent hb _
      refine ⟨.stop false, ?_⟩
      intro L _ h
      have hn : ¬ Feasible F S ∅ L := by
        intro hw
        obtain ⟨d,hd',_⟩ := h hw
        rw [Finset.card_eq_zero.mp he] at hd'
        exact Finset.notMem_empty _ hd'
      exact ⟨⟨LegalLog.nil F S,iff_of_false Bool.false_ne_true hn⟩,
        show spent + 0 ≤ 4 * F.card by omega⟩
    | succ k recIH =>
      intro E hE he hk spent hb hs
      have hne : E.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨d,hdE,hmin⟩ := Finset.exists_min_image E price hne
      obtain ⟨hg,ht,hh⟩ := spec d
      have hlt := ht d (Finset.mem_singleton_self d) (hd.2.1 d (hE hdE))
      obtain ⟨yes,hy⟩ := ih _ hg hlt
      have he' : (E.erase d).card = k := by rw [Finset.card_erase_of_mem hdE, he]; omega
      have ar : ∀ x, x ≤ F.card → spent ≤ (3-(k+1))*x → price d ≤ x →
          spent + price d ≤ (3-k)*x := by
        intro x _ hle hpx
        have ha : 3-k = 3-(k+1)+1 := by omega
        rw [ha,Nat.add_mul,Nat.one_mul]
        omega
      have hp : price d ≤ F.card := Nat.sub_le _ _
      have hb' := ar _ le_rfl hb hp
      have hs' : ∀ a ∈ E.erase d, spent + price d ≤ (3-k)*price a := by
        intro a ha
        have ha' := Finset.mem_of_mem_erase ha
        exact ar _ (Nat.sub_le _ _) (hs a ha') (hmin a ha')
      obtain ⟨no,hn⟩ := recIH (E.erase d) (Finset.Subset.trans (Finset.erase_subset _ _) hE)
        he' (by omega) _ hb' hs'
      let branch := fun b : Bool => if b then yes else no
      refine ⟨(prog d).bind branch, ?_⟩
      intro L hL hcov
      obtain ⟨hl,hsafe,ha,hiff⟩ := hh L hL
      have hcost : (exec L (prog d)).1.length ≤ price d := by unfold price; omega
      unfold CorrectOn
      rw [show exec L ((prog d).bind branch) =
        ((exec L (prog d)).1 ++ (exec L (branch (exec L (prog d)).2)).1,
          (exec L (branch (exec L (prog d)).2)).2) from run_bind _ _ _]
      cases h : (exec L (prog d)).2
      · have hcov' : Feasible F S ∅ L → ∃ a ∈ E.erase d, Feasible F S {a} L := by
          intro w
          obtain ⟨a,hmem,hw⟩ := hcov w
          have hne' : a ≠ d := by
            intro eq
            subst a
            exact Bool.false_ne_true (h.symm.trans (ha.mpr ((extension hL S _).mp hw).2))
          exact ⟨a,Finset.mem_erase.mpr ⟨hne',hmem⟩,hw⟩
        obtain ⟨⟨hs₀,ha₀⟩,hb₀⟩ := hn L hL hcov'
        refine ⟨⟨hsafe.append hs₀ Finset.Subset.rfl,ha₀⟩,?_⟩
        change spent + ((exec L (prog d)).1 ++ (exec L no).1).length ≤ _
        rw [List.length_append]
        omega
      · obtain ⟨⟨hs₁,ha₁⟩,hb₁⟩ := hy L (hL.mono hg)
        have htotal := (hs d hdE).trans (Nat.mul_le_mul_right (price d)
          (show 3-(k+1) ≤ 2 by omega))
        refine ⟨⟨hsafe.append hs₁ hg,ha₁.trans (hiff h).symm⟩,?_⟩
        change spent + ((exec L (prog d)).1 ++ (exec L yes).1).length ≤ _
        rw [List.length_append]
        unfold price at htotal hcost
        omega
  obtain ⟨t,ht⟩ := go D.card D Finset.Subset.rfl rfl hd.1 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  exact ⟨t, fun L h => by simpa only [Nat.zero_add] using ht L h (hd.2.2 L h)⟩

lemma quiet_delete {i : Fin m} (hi : i ∈ F) (hd : Downward F L) (hq : Quiet F S (S i)) :
    Feasible F S ∅ L ↔ Feasible (F.erase i) S ∅ L := by
  have he := Finset.erase_subset i F
  constructor
  · exact fun h => h.mono he Finset.Subset.rfl
  intro h
  have hq' : Quiet (F.erase i) S (S i) := fun _ hj => hq _ (he hj)
  have hn : Quiet (F.erase i) S ∅ := fun _ _ => not_crosses_empty_left _
  obtain ⟨b,hb⟩ := two_quiet (hd.mono he) h hq' hn (Finset.empty_subset _)
  apply restore hb (fun _ => ∅)
  intro j hj hne
  have eq : j = i := Classical.byContradiction fun hn' => hne (Finset.mem_erase.mpr ⟨hn',hj⟩)
  subst j
  exact ⟨⟨Finset.disjoint_empty_left _,(hd i hi).1⟩,by simp,by simp⟩

lemma complement_delete {i : Fin m} {W : Rows n}
    (hi : i ∈ F) (hd : Downward F L) (hs : S i ⊂ W) (hne : (S i).Nonempty)
    (hw : Quiet F S W) (hc : Quiet F S (W \ S i)) :
    Feasible F S ∅ L ↔ Feasible (F.erase i) S
      (if L i (W \ S i) then ∅ else {S i}) L := by
  have he := Finset.erase_subset i F
  constructor
  · intro h
    split
    · exact h.mono he Finset.Subset.rfl
    next hno =>
      obtain ⟨B,w⟩ := two_quiet hd h hw hc Finset.sdiff_subset
      have hW : W ∈ events F S B {W,W \ S i} := mem_req (by simp)
      have hC : W \ S i ∈ events F S B {W,W \ S i} := mem_req (by simp)
      have hA : S i ∪ B i ∈ events F S B {W,W \ S i} := mem_gain hi
      have hB : B i ∈ events F S B {W,W \ S i} := mem_loss hi
      have hsub := gain_in_region w.2 hW hA hB (w.1 i hi).1 hne hs
      have hx : S i ∪ B i = S i := by
        refine Finset.Subset.antisymm ?_ Finset.subset_union_left
        intro x hx
        by_contra hxs
        have hcx := Finset.mem_sdiff.mpr ⟨hsub hx,hxs⟩
        rcases (not_crosses_iff _ _).mp (w.2 _ hC _ hA) with h' | h' | h'
        · apply hno
          refine (hd i hi).2 _ _ ?_ (w.1 i hi).2
          intro y hy
          exact (Finset.mem_union.mp (h' hy)).resolve_left (Finset.mem_sdiff.mp hy).2
        · obtain ⟨y,hy⟩ := hne
          exact (Finset.mem_sdiff.mp (h' (Finset.mem_union_left _ hy))).2 hy
        · exact Finset.disjoint_left.mp h' hcx hx
      rw [hx] at hA
      exact (with_clade w (Finset.mem_insert_of_mem hA)).mono he Finset.Subset.rfl
  · intro h
    by_cases ht : L i (W \ S i) = true
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨b,hb⟩ := two_quiet (hd.mono he) h
        (W := W) (C := W \ S i) (fun _ hj => hw _ (he hj)) (fun _ hj => hc _ (he hj))
        Finset.sdiff_subset
      apply restore hb (fun _ => W \ S i)
      intro j hj hne'
      have eq : j = i := Classical.byContradiction fun hn => hne' (Finset.mem_erase.mpr ⟨hn,hj⟩)
      subst j
      refine ⟨⟨Finset.sdiff_disjoint,ht⟩,?_,by simp⟩
      rw [Finset.union_sdiff_of_subset hs.1]
      exact Finset.mem_insert_self _ _
    · simp only [ht] at h
      obtain ⟨b,hb⟩ := h
      have hb' : Witness (F.erase i) S (insert ∅ {S i}) L b := by
        refine ⟨hb.1, ?_⟩
        apply (hb.2.insert (A := ∅) (fun _ _ => not_crosses_empty_left _)).mono
        refine events_le ?_ (fun _ hj => Finset.mem_insert_of_mem (mem_gain hj))
          (fun _ hj => Finset.mem_insert_of_mem (mem_loss hj))
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hX
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (mem_req hX)
      apply restore hb' (fun _ => ∅)
      intro j hj hne'
      have eq : j = i := Classical.byContradiction fun hn => hne' (Finset.mem_erase.mpr ⟨hn,hj⟩)
      subst j
      exact ⟨⟨Finset.disjoint_empty_left _,(hd _ hi).1⟩,by simp,by simp⟩

theorem linear_queries (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) :
    Solver F S Q := by
  suffices h : ∀ k : ℕ, ∀ G : Finset (Fin m), G.card ≤ k → Solver G S ∅ from
    prescribed F S Q (fun G _ => h G.card G le_rfl)
  have emptyCase : Solver ∅ S ∅ := by
    refine ⟨.stop true, ?_⟩
    intro L _
    have ok : Feasible ∅ S ∅ L := by
      refine ⟨fun _ => ∅, by simp, ?_⟩
      simpa [events] using (laminar_empty (α := Fin n))
    exact ⟨⟨LegalLog.nil ∅ S,iff_of_true rfl ok⟩,Nat.zero_le _⟩
  intro k
  induction k with
  | zero =>
    intro G h
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
    exact emptyCase
  | succ k ih =>
    intro G h
    by_cases he : G = ∅
    · rw [he]
      exact emptyCase
    rcases short_list (Finset.nonempty_iff_ne_empty.mpr he) S with
      ⟨i,hi,hq⟩ | ⟨i,hi,W,hs,hne,hw,hc⟩ | ⟨D,hd⟩
    · have hlt := Finset.card_erase_lt_of_mem hi
      obtain ⟨t,ht⟩ := ih (G.erase i) (by omega)
      refine ⟨t, ?_⟩
      intro L hL
      obtain ⟨⟨ha,hb⟩,hl⟩ := ht L (hL.mono (Finset.erase_subset i G))
      exact ⟨⟨fun x hx => ⟨Finset.mem_of_mem_erase (ha x hx).1,(ha x hx).2⟩,
        hb.trans (quiet_delete hi hL hq).symm⟩,by omega⟩
    · have hlt := Finset.card_erase_lt_of_mem hi
      have sub : ∀ A ⊆ G.erase i, Solver A S ∅ := by
        intro A ha
        have hle := Finset.card_le_card ha
        exact ih A (by omega)
      have choices : ∀ b : Bool, Solver (G.erase i) S (if b then ∅ else {S i}) :=
        fun b => prescribed _ _ _ sub
      let k' := fun b => Classical.choose (choices b)
      refine ⟨.ask (i,W \ S i) k', ?_⟩
      intro L hL
      let b := L i (W \ S i)
      obtain ⟨⟨ha,hb⟩,hl⟩ := Classical.choose_spec (choices b) L
        (hL.mono (Finset.erase_subset i G))
      refine ⟨⟨?_,hb.trans (complement_delete hi hL hs hne hw hc).symm⟩,?_⟩
      · change LegalLog G S ((i,W \ S i) :: (exec L (k' b)).1)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hi,Finset.sdiff_disjoint⟩
        · exact ⟨Finset.mem_of_mem_erase (ha x hx).1,(ha x hx).2⟩
      · change ((i,W \ S i) :: (exec L (k' b)).1).length ≤ _
        rw [List.length_cons]
        change (exec L (k' b)).1.length ≤ _ at hl
        omega
    · exact trials G S (fun A _ hlt => ih A (by omega)) D hd

end PersistentPhylogeny.Hereditary
