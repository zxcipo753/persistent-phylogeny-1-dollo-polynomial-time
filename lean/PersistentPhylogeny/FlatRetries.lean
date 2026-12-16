module

public import PersistentPhylogeny.NegativeLayers
public import PersistentPhylogeny.Retries

@[expose] public section

/-! The retry convention matters to the exact count. The full graph is
read column by column. Each recursive state contains a single graph.
In particular, no graph substituted for a component contains a hidden
edge. Both source policies use the same rollback and short-circuit code. -/
namespace PersistentPhylogeny.Search

def readAll {n m : ℕ} (M : Fin n → Fin m → Bool) : Graph :=
  plain ((List.finRange m).map (fun i => mask (fun r => M r i)))

def branches (active : Bool) (g : Graph) : List (List Graph) :=
  if compatible g.red then
    (candidates g active).map (fun q => parts (batch g q))
  else []

def flatExpand (active : Bool) : State → List (List State)
  | [] => [[]]
  | g :: _ => (branches active g).map (List.map (fun a => [a]))

def flatStep (active : Bool) (f : State → Answer) (s : State) : Answer :=
  let r := alternatives f (flatExpand active s)
  (r.1,r.2+1)

def flat (active : Bool) (fuel : ℕ) : State → Answer :=
  Nat.rec (motive := fun _ => State → Answer) (fun _ => (false,0))
    (fun _ => flatStep active) fuel

def initialTrial (active : Bool) (fuel : ℕ) (g : Graph) (q : List ℕ) : Answer :=
  conjunction (flat active fuel) ((parts (batch g q)).map (fun a => [a]))

lemma clean_hidden (g : Graph) : (clean g).hidden = g.hidden := by
  suffices ∀ (l : List ℕ) (a : Graph),
      (l.foldl (fun s _ => dropFree s) a).hidden = a.hidden from this (edges g) g
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons x xs ih => exact fun a => ih (dropFree a)

lemma batch_hidden (g : Graph) (q : List ℕ) : (batch g q).hidden = g.hidden := by
  induction q generalizing g with
  | nil => rfl
  | cons x xs ih =>
    change (batch (play g x) xs).hidden = _
    rw [ih,play]
    split
    · exact clean_hidden _
    · rfl

lemma parts_hidden {g a : Graph} (h : g.hidden = 0) (ha : a ∈ parts g) : a.hidden = 0 := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  simp [restricted,h]

lemma child_plain {active : Bool} {g : Graph} (hg : g.hidden = 0)
    {l : List Graph} (hl : l ∈ branches active g) {a : Graph} (ha : a ∈ l) :
    a.hidden = 0 := by
  unfold branches at hl
  split at hl
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
    exact parts_hidden ((batch_hidden g q).trans hg) ha
  · contradiction

lemma compare_and (f h : State → Answer) (xs : List Graph)
    (eq : ∀ x ∈ xs, x.hidden = 0 ∧ f [x] = h [x]) :
    conjunction f (xs.map (fun a => [a])) = conjunction h (xs.map (enter [])) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hz,he⟩ := eq x List.mem_cons_self
    have he' : enter [] x = [x] := by simp [enter,hz]
    have ht := ih (fun y hy => eq y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,conjunction,he',he,ht]

lemma compare_or (f h : State → Answer) (bs : List (List Graph))
    (eq : ∀ l ∈ bs, ∀ x ∈ l, x.hidden = 0 ∧ f [x] = h [x]) :
    alternatives f (bs.map (List.map (fun a => [a]))) =
      alternatives h (bs.map (List.map (enter []))) := by
  induction bs with
  | nil => rfl
  | cons l ls ih =>
    have he := compare_and f h l (eq l List.mem_cons_self)
    have ht := ih (fun y hy => eq y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,alternatives,he,ht]

/-- With no compressed attachment, the two interpreters take precisely
the same branches and return the same Boolean and number of calls. -/
theorem flat_visit (fuel : ℕ) (g : Graph) (hg : g.hidden = 0) :
    flat true fuel [g] = visit fuel [g] := by
  induction fuel generalizing g with
  | zero => rfl
  | succ k ih =>
    have he := compare_or (flat true k) (visit k) (branches true g)
      (fun _ hl x hx => ⟨child_plain hg hl hx,ih x (child_plain hg hl hx)⟩)
    change ((alternatives (flat true k) ((branches true g).map (List.map (fun a => [a])))).1,
      (alternatives (flat true k) ((branches true g).map (List.map (fun a => [a])))).2+1) = _
    rw [he]
    rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

lemma residual_zero :
    parts (batch (readAll (data 0)) [24]) = [stuck] := by
  rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide

lemma ordinary_children :
    branches false stuck =
      [[plain [9,12] [12,7]],[plain [3,9] [3,7]]] ∧
    branches false (plain [9,12] [12,7]) = [] ∧
    branches false (plain [3,9] [3,7]) =
      [[plain [9] [12,3,7]],[plain [3] [6,3]]] ∧
    branches false (plain [9] [12,3,7]) = [] ∧
    branches false (plain [3] [6,3]) = [] := by
  refine ⟨?_, by decide, ?_, by decide, by decide⟩
  · have hc : compatible stuck.red = true := by decide
    have hcand : candidates stuck false = [[3], [12]] := by decide
    have h1 : parts (batch stuck [3]) = [plain [9,12] [12,7]] := by
      rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide
    have h2 : parts (batch stuck [12]) = [plain [3,9] [3,7]] := by
      rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide
    simp only [branches, hc, ↓reduceIte, hcand, List.map_cons, List.map_nil, h1, h2]
  · have hc : compatible (plain [3,9] [3,7]).red = true := by decide
    have hcand : candidates (plain [3,9] [3,7]) false = [[3], [9]] := by decide
    have h1 : parts (batch (plain [3,9] [3,7]) [3]) = [plain [9] [12,3,7]] := by
      rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide
    have h2 : parts (batch (plain [3,9] [3,7]) [9]) = [plain [3] [6,3]] := by
      rw [parts_of_eq _ [7] (by decide), ms_singleton]; decide
    simp only [branches, hc, ↓reduceIte, hcand, List.map_cons, List.map_nil, h1, h2]

lemma flat_succ (a : Bool) (k : ℕ) (g : Graph) :
    flat a (k+1) [g] = ((alternatives (flat a k) (flatExpand a [g])).1,
      (alternatives (flat a k) (flatExpand a [g])).2+1) := rfl

lemma no_children {a : Bool} {g : Graph} (h : branches a g = []) (k : ℕ) :
    flat a (k+1) [g] = (false,1) := by
  rw [flat_succ,flatExpand,h]
  rfl

theorem ordinary_seed_count (k : ℕ) :
    initialTrial false (k+3) (readAll (data 0)) [24] = (false,5) ∧
    initialTrial true (k+3) (readAll (data 0)) [24] = matrixTrial (data 0) [24] ∧
    (initialTrial false (k+3) (readAll (data 0)) [24]).2 ≠ 3*2^0-2 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := ordinary_children
  have hright : flat false (k+2) [plain [3,9] [3,7]] = (false,3) := by
    rw [flat_succ,flatExpand,h₂]
    simp only [List.map_cons,List.map_nil,alternatives,conjunction,no_children h₃ k,
      no_children h₄ k,Bool.false_eq_true,↓reduceIte]
  have hroot : flat false (k+3) [stuck] = (false,5) := by
    rw [flat_succ,flatExpand,h₀]
    simp only [List.map_cons,List.map_nil,alternatives,conjunction,no_children h₁ (k+1),
      hright,Bool.false_eq_true,↓reduceIte]
  have ht : branches true stuck = [] := (transition_table true).1
  have hp := ((matrix_calls 0).2 [24] (by simp)).1
  simp only [initialTrial,residual_zero,List.map_cons,List.map_nil,conjunction,
    hroot,no_children ht (k+2),hp,Bool.false_eq_true,↓reduceIte]; decide

lemma negative_children :
    branches false (readAll (cycleData 1)) =
      [[seed false,companion],[plain [3,5,10,12,63,96] [63]]] ∧
    branches false (plain [3,5,10,12,63,96] [63]) =
      [[plain [3,5,10,12,96] [64,63]],[seed false]] ∧
    branches false (plain [3,5,10,12,96] [64,63]) = [] ∧
    branches false (seed false) = [] := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · have hc : compatible (readAll (cycleData 1)).red = true := by decide
    have hcand : candidates (readAll (cycleData 1)) false = [[63], [192]] := by decide
    have h1 : parts (batch (readAll (cycleData 1)) [63]) = [seed false, companion] := by
      rw [parts_of_eq _ [15, 224] (by decide), ms_pair_le _ _ (by decide)]; decide
    have h2 : parts (batch (readAll (cycleData 1)) [192]) = [plain [3,5,10,12,63,96] [63]] := by
      rw [parts_of_eq _ [127] (by decide), ms_singleton]; decide
    simp only [branches, hc, ↓reduceIte, hcand, List.map_cons, List.map_nil, h1, h2]
  · have hc : compatible (plain [3,5,10,12,63,96] [63]).red = true := by decide
    have hcand : candidates (plain [3,5,10,12,63,96] [63]) false = [[63], [96]] := by decide
    have h1 : parts (batch (plain [3,5,10,12,63,96] [63]) [63]) = [plain [3,5,10,12,96] [64,63]] := by
      rw [parts_of_eq _ [127] (by decide), ms_singleton]; decide
    have h2 : parts (batch (plain [3,5,10,12,63,96] [63]) [96]) = [seed false] := by
      rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide
    simp only [branches, hc, ↓reduceIte, hcand, List.map_cons, List.map_nil, h1, h2]

theorem ordinary_cycle_count (k : ℕ) :
    flat false (k+3) [readAll (cycleData 1)] = (false,5) ∧
    cycleSearch (cycleData 1) = (false,4) ∧
    (flat false (k+3) [readAll (cycleData 1)]).2 ≠ 3*2^1-2 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := negative_children
  have hright : flat false (k+2) [plain [3,5,10,12,63,96] [63]] = (false,3) := by
    rw [flat_succ,flatExpand,h₁]
    simp only [List.map_cons,List.map_nil,alternatives,conjunction,no_children h₂ k,
      no_children h₃ k,Bool.false_eq_true,↓reduceIte]
  have hroot : flat false (k+3) [readAll (cycleData 1)] = (false,5) := by
    rw [flat_succ,flatExpand,h₀]
    simp only [List.map_cons,List.map_nil,alternatives,conjunction,no_children h₃ (k+1),
      hright,Bool.false_eq_true,↓reduceIte]
  rw [hroot,(cycle_calls 1).2.1]
  decide

lemma seed_eligible :
    [24] ∈ candidates (readAll (data 0)) false ∧
    [24] ∈ candidates (readAll (data 0)) true := by decide

lemma active_cycle_edges :
    branches true (readAll (cycleData 1)) =
      [[seed false,companion],[plain [3,5,10,12,63,96] [63]]] ∧
    branches true (plain [3,5,10,12,63,96] [63]) = [[seed false]] := by
  refine ⟨?_, ?_⟩
  · have hc : compatible (readAll (cycleData 1)).red = true := by decide
    have hcand : candidates (readAll (cycleData 1)) true = [[63], [192]] := by decide
    have h1 : parts (batch (readAll (cycleData 1)) [63]) = [seed false, companion] := by
      rw [parts_of_eq _ [15, 224] (by decide), ms_pair_le _ _ (by decide)]; decide
    have h2 : parts (batch (readAll (cycleData 1)) [192]) = [plain [3,5,10,12,63,96] [63]] := by
      rw [parts_of_eq _ [127] (by decide), ms_singleton]; decide
    simp only [branches, hc, ↓reduceIte, hcand, List.map_cons, List.map_nil, h1, h2]
  · have hc : compatible (plain [3,5,10,12,63,96] [63]).red = true := by decide
    have hcand : candidates (plain [3,5,10,12,63,96] [63]) true = [[96]] := by decide
    have h1 : parts (batch (plain [3,5,10,12,63,96] [63]) [96]) = [seed false] := by
      rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide
    simp only [branches, hc, ↓reduceIte, hcand, List.map_cons, List.map_nil, h1]

/-- The full matrix evaluator itself separates the two source lists.
The fuel is arbitrary once every branch has enough recursive entries. -/
theorem flat_policy_counts (k : ℕ) :
    [24] ∈ candidates (readAll (data 0)) false ∧
    [24] ∈ candidates (readAll (data 0)) true ∧
    initialTrial false (k+3) (readAll (data 0)) [24] = (false,5) ∧
    initialTrial true (k+3) (readAll (data 0)) [24] = (false,1) ∧
    flat false (k+3) [readAll (cycleData 1)] = (false,5) ∧
    flat true (k+3) [readAll (cycleData 1)] = (false,4) := by
  have hs : branches true (seed false) = [] := (transition_table false).1
  obtain ⟨hl,hm⟩ := active_cycle_edges
  have hu : flat true (k+2) [plain [3,5,10,12,63,96] [63]] = (false,2) := by
    rw [flat_succ,flatExpand,hm]
    simp only [List.map_cons,List.map_nil,alternatives,conjunction,no_children hs k,
      Bool.false_eq_true,↓reduceIte]
  have h₀ := ordinary_seed_count k
  have h₁ := ordinary_cycle_count k
  refine ⟨seed_eligible.1,seed_eligible.2,h₀.1,
    h₀.2.1.trans (((matrix_calls 0).2 [24] (by simp)).1),h₁.1,?_⟩
  rw [flat_succ,flatExpand,hl]
  simp only [List.map_cons,List.map_nil,alternatives,conjunction,no_children hs (k+1),
    hu,Bool.false_eq_true,↓reduceIte]

end PersistentPhylogeny.Search
