module

public import PersistentPhylogeny.Counterexamples
public import Mathlib.Data.List.Permutation

@[expose] public section

/-! Explicit mask search on small projections. Bit zero is the first row.
The extra edge 'hidden' records connectivity of an attached subinstance.
It is omitted from projected safety tests and cannot be cleaned as a
universal. A stand-alone graph has hidden = 0. -/
namespace PersistentPhylogeny.Search

structure Graph where
  black : List ℕ
  red : List ℕ
  hidden : ℕ := 0
  deriving DecidableEq, Repr

def meet (a b : ℕ) := (a &&& b) != 0
def sub (a b : ℕ) := (a &&& b) == a
def total (a : List ℕ) := a.foldl (fun x y => x ||| y) 0

def edges (g : Graph) : List ℕ :=
  (if g.hidden == 0 then [] else [g.hidden]) ++ g.black ++ g.red

def grow (g : Graph) (s : ℕ) : ℕ :=
  let es := edges g
  es.foldl (fun u _ => es.foldl (fun w e => if meet w e then w ||| e else w) u) s

def dropFree (g : Graph) : Graph :=
  let keep := fun x => grow g x != x
  ⟨g.black.filter keep,g.red.filter keep,g.hidden⟩

def clean (g : Graph) : Graph :=
  (edges g).foldl (fun s _ => dropFree s) g

def play (g : Graph) (s : ℕ) : Graph :=
  if g.black.contains s then
    let d := grow g s ^^^ s
    clean ⟨g.black.erase s, if d == 0 || g.red.contains d then g.red else d :: g.red, g.hidden⟩
  else g

def batch (g : Graph) (q : List ℕ) := q.foldl play g

def compatible (xs : List ℕ) : Bool :=
  xs.all fun x => xs.all fun y => !meet x y || sub x y || sub y x

def maximal (b : List ℕ) : List ℕ :=
  b.filter (fun x => !(b.any (fun y => x != y && sub x y)))

def skeleton (g : Graph) (active : Bool) : Graph :=
  let b := maximal g.black
  let u := total (edges g)
  ⟨b,if active then g.red.filter (fun x => !(b.contains (u ^^^ x))) else [],0⟩

def incidence (b : List ℕ) (x : ℕ) := b.filter (meet x)

def subsetList (p q : List ℕ) := p.all (fun x => q.contains x)

def reducible (fuel : ℕ) : Graph → Bool :=
  Nat.rec (motive := fun _ => Graph → Bool)
    (fun g => g.black.isEmpty && g.red.isEmpty)
    (fun _ recFn g =>
      if g.black.isEmpty then g.red.isEmpty else g.black.any (fun s => recFn (play g s))) fuel

def rows (g : Graph) : List ℕ :=
  let u := total (edges g)
  ((List.range (Nat.log2 u + 1)).map (fun i => 1 <<< i)).filter (meet u)

def safe (g : Graph) (x : ℕ) : Bool :=
  let q := incidence g.black x
  let d := incidence g.red x
  let minimal := (rows g).all fun y =>
    let b := incidence g.black y
    let r := incidence g.red y
    !(subsetList b q && subsetList r d && (b != q || r != d))
  minimal && q.permutations'.all (fun order =>
    let z := batch g order
    !meet x (total (edges z)) && reducible z.black.length z)

def candidates (g : Graph) (active : Bool) : List (List ℕ) :=
  let m := skeleton g active
  let xs := rows m
  let qs := xs.filter fun x =>
    let q := incidence m.black x
    !q.isEmpty && (xs.all fun y =>
      let b := incidence m.black y
      b.isEmpty || b == q || !subsetList b q) && safe m x
  (qs.map (incidence m.black)).eraseDups

def degenerate (g : Graph) : Bool :=
  let m := skeleton g false
  let ps := ((rows m).map (incidence m.black)).eraseDups
  let co := m.black.map (fun s => m.black.erase s)
  co.all ps.contains && ps.all (fun q => q == m.black || co.contains q)

def restricted (g : Graph) (u : ℕ) : Graph :=
  ⟨g.black.filter (meet u), g.red.filter (meet u), if meet u g.hidden then g.hidden else 0⟩

def parts (g : Graph) : List Graph :=
  (((edges g).map (grow g)).eraseDups.mergeSort (fun a b => decide (a ≤ b))).map (restricted g)

def trials (g : Graph) : List (List Graph) :=
  if compatible g.red then
    (candidates g true).map (fun q => parts (batch g q))
  else []

lemma ms_singleton (r : ℕ → ℕ → Bool) (a : ℕ) : [a].mergeSort r = [a] := by
  simp [List.mergeSort_singleton]

lemma ms_pair_le (a b : ℕ) (h : a ≤ b) :
    [a, b].mergeSort (fun x y => decide (x ≤ y)) = [a, b] :=
  List.mergeSort_eq_self (· ≤ ·) (by simp [h])

lemma parts_of_eq (g : Graph) (l : List ℕ)
    (h : ((edges g).map (grow g)).eraseDups = l) :
    parts g = (l.mergeSort (fun a b => decide (a ≤ b))).map (restricted g) := by
  rw [parts, h]

def plain (b : List ℕ) (r : List ℕ := []) : Graph := ⟨b,r,0⟩

def tiny := plain [7,10,12]
def large := plain [59,7,14,28]
def hiddenFour := plain [7,14,10,12]
def hiddenFive := plain [29,3,6,12]
def star := plain [3,5,9,1]
def splitGraph := plain [15,126,6,12,48,96]
def batchFive := plain [3,9,12,24,15]
def batchSix := plain [3,9,12,56,47,31]
def stuck := plain [3,9,12] [7]

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem branching :
    candidates tiny true = [[7]] ∧ play tiny 7 = plain [10,12] [8] ∧
    candidates (play tiny 7) true = [[10],[12]] ∧
    play (play tiny 7) 10 = plain [] ∧ play (play tiny 7) 12 = plain [] ∧
    play hiddenFour 7 = play tiny 7 ∧ candidates hiddenFour true = [[7],[14]] ∧
    candidates (play (plain [3,13,23]) 23) true = [[3],[13]] ∧
    candidates (play (plain [15,6,12]) 15) true = [[6],[12]] ∧
    play (plain [3,6]) 3 = plain [] := by decide

theorem nondegenerate :
    candidates hiddenFive true = [[29]] ∧
    candidates (play hiddenFive 29) true = [[3],[12]] ∧
    degenerate hiddenFive = false ∧ degenerate (play hiddenFive 29) = false ∧
    candidates large true = [[59]] ∧ play large 59 = plain [7,14,28] [4] ∧
    degenerate large = false ∧ degenerate (play large 59) = false ∧
    candidates (play large 59) true = [[7],[28]] ∧
    parts (batch large [59,7]) = [plain [14,28] [24,4]] ∧
    parts (batch large [59,28]) = [plain [7,14] [3,4]] ∧
    batch large [59,7,14] = plain [] ∧ batch large [59,28,14] = plain [] := by
  have hp1 : parts (batch large [59,7]) = [plain [14,28] [24,4]] := by
    rw [parts_of_eq _ [30] (by decide), ms_singleton]; decide
  have hp2 : parts (batch large [59,28]) = [plain [7,14] [3,4]] := by
    rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, hp1, hp2, by decide, by decide⟩

theorem split_example :
    candidates splitGraph true = [[15],[126]] ∧
    parts (play splitGraph 15) = [plain [6,12],plain [48,96]] ∧
    candidates (plain [6,12]) true = [[6],[12]] ∧
    candidates (plain [48,96]) true = [[48],[96]] := by
  have hp : parts (play splitGraph 15) = [plain [6,12],plain [48,96]] := by
    rw [parts_of_eq _ [14, 112] (by decide), ms_pair_le _ _ (by decide)]; decide
  exact ⟨by decide, hp, by decide, by decide⟩

theorem empty_active :
    candidates star true = [[3],[5],[9]] ∧
    (candidates star true).all (fun q => (candidates (batch star q) true).isEmpty) = true ∧
    candidates (play star 3) false = [[5],[9]] ∧
    safe (skeleton (play star 3) true) 1 = true ∧
    batch (skeleton (play star 3) true) [5,9] = plain [] ∧
    batch (skeleton (play star 3) true) [9,5] = plain [] := by decide

theorem shortcut :
    maximal batchFive.black = [24,15] ∧ maximal batchSix.black = [56,47,31] ∧
    degenerate batchFive = true ∧ degenerate batchSix = true ∧
    (∀ q ∈ (maximal batchFive.black).permutations', batch batchFive q = stuck) ∧
    (∀ q ∈ (maximal batchSix.black).permutations', batch batchSix q = stuck) ∧
    reducible 3 stuck = false := by decide

/-! Search with full rollback and early termination. A state is a stack
of graphs. The top graph can expose its hidden component by clearing
its incident black edges. All recursive entries cost exactly one call. -/
abbrev State := List Graph
abbrev Answer := Bool × ℕ

def enter (tail : State) (g : Graph) : State :=
  if g.hidden == 0 then [g] else if g.black.isEmpty then tail else g :: tail

def expand : State → List (List State)
  | [] => [[]]
  | g :: tail => (trials g).map (List.map (enter tail))

def conjunction (f : State → Answer) : List State → Answer
  | [] => (true,0)
  | s :: ss =>
    let r := f s
    if r.1 then
      let z := conjunction f ss
      (z.1,r.2+z.2)
    else (false,r.2)

def alternatives (f : State → Answer) : List (List State) → Answer
  | [] => (false,0)
  | option :: more =>
    let r := conjunction f option
    if r.1 then (true,r.2)
    else
      let z := alternatives f more
      (z.1,r.2+z.2)

def visitStep (f : State → Answer) (s : State) : Answer :=
  let r := alternatives f (expand s)
  (r.1,r.2+1)

def visit (fuel : ℕ) : State → Answer :=
  Nat.rec (motive := fun _ => State → Answer) (fun _ => (false,0)) (fun _ => visitStep) fuel

def seed (red : Bool) := if red then stuck else plain [3,5,10,12]

def layer (red : Bool) : Graph := ⟨[63,96,192],if red then [7] else [],15⟩
def middle (red : Bool) : Graph := ⟨[63,96],if red then [63,7] else [63],15⟩
def exposed (red : Bool) : Graph := ⟨[],if red then [7] else [],15⟩
def companion := plain [96,192] [192]

private lemma parts_batch_layer_q1 (red : Bool) :
    parts (batch (layer red) [63]) = [exposed red, companion] := by
  cases red
  · rw [parts_of_eq _ [15, 224] (by decide), ms_pair_le _ _ (by decide)]; decide
  · rw [parts_of_eq _ [15, 224] (by decide), ms_pair_le _ _ (by decide)]; decide

private lemma parts_batch_layer_q2 (red : Bool) :
    parts (batch (layer red) [192]) = [middle red] := by
  cases red
  · rw [parts_of_eq _ [127] (by decide), ms_singleton]; decide
  · rw [parts_of_eq _ [127] (by decide), ms_singleton]; decide

private lemma parts_batch_middle (red : Bool) :
    parts (batch (middle red) [96]) = [exposed red] := by
  cases red
  · rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide
  · rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide

theorem transition_table (red : Bool) :
    trials (seed red) = [] ∧
    trials (layer red) = [[exposed red, companion], [middle red]] ∧
    trials (middle red) = [[exposed red]] := by
  refine ⟨?_, ?_, ?_⟩
  · cases red <;> decide
  · have hc : compatible (layer red).red = true := by cases red <;> decide
    have hcand : candidates (layer red) true = [[63], [192]] := by cases red <;> decide
    simp only [trials, hc, ↓reduceIte, hcand, List.map_cons, List.map_nil,
      parts_batch_layer_q1, parts_batch_layer_q2]
  · have hc : compatible (middle red).red = true := by cases red <;> decide
    have hcand : candidates (middle red) true = [[96]] := by cases red <;> decide
    simp only [trials, hc, ↓reduceIte, hcand, List.map_cons, List.map_nil, parts_batch_middle]

def nest (red : Bool) (k : ℕ) : State := List.replicate k (layer red) ++ [seed red]

lemma expand_layer (red : Bool) (tail : State) :
    expand (layer red :: tail) = [[tail,[companion]], [middle red :: tail]] := by
  exact congrArg (List.map (List.map (enter tail))) (transition_table red).2.1

lemma expand_middle (red : Bool) (tail : State) : expand (middle red :: tail) = [[tail]] := by
  exact congrArg (List.map (List.map (enter tail))) (transition_table red).2.2

lemma visit_succ (k : ℕ) (s : State) :
    visit (k+1) s = ((alternatives (visit k) (expand s)).1,
      (alternatives (visit k) (expand s)).2 + 1) := rfl

lemma visit_middle {k c : ℕ} {s : State} (red : Bool) (h : visit k s = (false,c)) :
    visit (k+1) (middle red :: s) = (false,c+1) := by
  rw [visit_succ,expand_middle]
  simp [alternatives,conjunction,h]

theorem visits (red : Bool) (k fuel : ℕ) (hf : 2*k < fuel) :
    visit fuel (nest red k) = (false,3*2^k-2) := by
  induction k generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hx : expand (nest red 0) = [] := by
        change (trials (seed red)).map (List.map (enter [])) = []
        simp only [(transition_table red).1,List.map_nil]
      simp [visit_succ,hx,alternatives]
  | succ k ih =>
    obtain ⟨f,rfl⟩ : ∃ f, fuel = f+1+1 := ⟨fuel-2,by omega⟩
    have hs := ih (f+1) (by omega)
    have hm := visit_middle red (ih f (by omega))
    have hpow : 1 ≤ 2^k := Nat.one_le_two_pow
    have hc : (3*2^k-2) + ((3*2^k-2)+1) + 1 = 3*2^(k+1)-2 := by
      rw [Nat.pow_succ]
      omega
    have he : nest red (k+1) = layer red :: nest red k := by
      simp [nest,List.replicate_succ]
    rw [he,visit_succ,expand_layer]
    simp only [alternatives,conjunction,hs,hm,Bool.false_eq_true,↓reduceIte,Nat.add_zero,hc]

def cap : Graph := ⟨[24,15],[],15⟩

theorem cap_orders :
    candidates cap true = [[15],[24]] ∧ degenerate cap = true ∧
    parts (batch cap [24,15]) = [exposed true] ∧
    parts (batch cap [15,24]) = [exposed true] ∧
    parts (batch cap [24]) = [exposed true] := by
  have h1 : parts (batch cap [24,15]) = [exposed true] := by
    rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide
  have h2 : parts (batch cap [15,24]) = [exposed true] := by
    rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide
  have h3 : parts (batch cap [24]) = [exposed true] := by
    rw [parts_of_eq _ [15] (by decide), ms_singleton]; decide
  exact ⟨by decide, by decide, h1, h2, h3⟩

def firstTrial (k : ℕ) (q : List ℕ) : Answer :=
  conjunction (visit (2*k+1)) ((parts (batch cap q)).map (enter (nest true k)))

theorem positive_first_trial (k : ℕ) :
    HasZeroRootPersistentTree (5 + 4*k) (5 + 3*k)
      (Counterexamples.matrixOfSupports (Counterexamples.KkSupports k)) ∧
    ∀ q ∈ ([[24],[24,15],[15,24]] : List (List ℕ)),
      firstTrial k q = (false,3*2^k-2) ∧ 2^k ≤ (firstTrial k q).2 := by
  refine ⟨Counterexamples.Kk_feasible_all_k k,?_⟩
  intro q hq
  have he : parts (batch cap q) = [exposed true] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact cap_orders.2.2.2.2
    · exact cap_orders.2.2.1
    · exact cap_orders.2.2.2.1
  rw [firstTrial,he]
  change conjunction (visit (2*k+1)) [nest true k] = _ ∧ 2^k ≤
    (conjunction (visit (2*k+1)) [nest true k]).2
  have hv := visits true k (2*k+1) (by omega)
  have hpow : 1 ≤ 2^k := Nat.one_le_two_pow
  have he' : conjunction (visit (2*k+1)) [nest true k] = (false,3*2^k-2) := by
    simp [conjunction,hv]
  refine ⟨he',?_⟩
  rw [he']
  change 2^k ≤ 3*2^k-2
  omega

end PersistentPhylogeny.Search
