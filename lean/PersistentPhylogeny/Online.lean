module

public import PersistentPhylogeny.ClockRace

@[expose] public section

/-! Suspended structural jobs. The transition consumes one paid slot.
A worker exposes no total remaining time. The result on a tick is the
list of buffers which have just become ready, in worker order. -/
namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ}

inductive Worker (n m : ℕ) where
  | done (out : Option (Store n m)) (log : List (Query m n))
  | step (nextSlot : Unit → Worker n m)

def waitSlots : ℕ → (Unit → Worker n m) → Worker n m
  | 0, f => f ()
  | k+1, f => .step (fun _ => waitSlots k f)

def worker (M : Bank n m) :
    ℕ → Store n m → List (Rows n) → List (Query m n) → Worker n m
  | _, s, [], q => .done (some s) q
  | 0, _, _::_, q => .done none q
  | k+1, s, d::ds, q =>
    waitSlots n fun _ =>
      if d ∈ s.H then worker M k s ds q
      else if Fits s d then
        waitSlots (n+m) fun _ =>
          let F := crossed M s d
          waitSlots (n*F.card) fun _ =>
            worker M k (after M s d) (push M d F++ds) (q++ask M d F)
      else .done none q

def spawn (M : Bank n m) (s : Store n m) (ds : List (Rows n)) : Worker n m :=
  waitSlots (n+m) fun _ => worker M (ds.length+2*s.live.card) s ds []

/-- Used in proofs only. The executing scheduler has no access to this
fold over the remainder of a worker. -/
def describe : Worker n m → Job n m
  | .done out q => ⟨out,0,q⟩
  | .step f => bill 1 [] (describe (f ()))

lemma waits (k : ℕ) (f : Unit → Worker n m) :
    describe (waitSlots k f) = bill k [] (describe (f ())) := by
  induction k with
  | zero => simp [waitSlots,bill]
  | succ k ih =>
    rw [waitSlots,describe,ih]
    simp [bill,Nat.add_assoc,Nat.add_left_comm]

lemma worker_eq (M : Bank n m) (k : ℕ) (s : Store n m) (ds : List (Rows n))
    (q : List (Query m n)) :
    describe (worker M k s ds q) = bill 0 q (queue M k s ds) := by
  induction k generalizing s ds q with
  | zero => cases ds <;> simp [queue,worker,describe,reject,bill]
  | succ k ih =>
    cases ds with
    | nil => simp [queue,worker,describe,bill]
    | cons d ds =>
      rw [worker,waits,queue]
      dsimp only
      split
      · rw [ih]
        simp [bill]
      · split
        · rw [waits]
          rw [waits,ih]
          simp [bill,Nat.add_assoc]
        · simp [reject,describe,bill]

lemma spawn_eq (M : Bank n m) (s : Store n m) (ds : List (Rows n)) :
    describe (spawn M s ds) = launch M s ds := by
  rw [spawn,waits,worker_eq]
  simp [launch,bill]

def poll : Worker n m → Option (Job n m)
  | .done o q => some ⟨o,0,q⟩
  | .step _ => none

def advance : Worker n m → Option (Worker n m)
  | .done _ _ => none
  | .step f => some (f ())

def firstSuccess (L : Rule (Fin m) n) : List (Job n m) → Option (Store n m)
  | [] => none
  | j::js =>
    match completeJob L j with
    | some t => some t
    | none => firstSuccess L js

def online (L : Rule (Fin m) n) : ℕ → List (Worker n m) → ℕ × Option (Store n m)
  | 0, ws => (0,firstSuccess L (ws.filterMap poll))
  | k+1, ws =>
    match firstSuccess L (ws.filterMap poll) with
    | some s => (0,some s)
    | none =>
      let a := online L k (ws.filterMap advance)
      (a.1+1,a.2)

def instant (j : Job n m) : Job n m := ⟨j.out,0,j.qs⟩

def atTick (c : ℕ) (js : List (Job n m)) :=
  (js.filter (fun j => decide (j.ticks = c))).map instant

lemma release (L : Rule (Fin m) n) (c : ℕ) (js : List (Job n m)) :
    firstSuccess L (atTick c js) = arrive L c js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    unfold atTick at *
    rw [arrive,List.filter_cons]
    simp only [decide_eq_true_eq]
    split
    · rw [List.map_cons,firstSuccess,ih]
      rfl
    · exact ih

lemma ready_now (ws : List (Worker n m)) :
    ws.filterMap poll = atTick 0 (ws.map describe) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    unfold atTick at *
    cases a with
    | done => simp [poll,describe,instant,ih]
    | step f =>
      have ne : 1+(describe (f ())).ticks ≠ 0 := by omega
      simp only [List.filterMap_cons,poll,List.map_cons,describe,bill,List.filter_cons,
        decide_eq_true_eq,ne,↓reduceIte,ih]

lemma ready_later (ws : List (Worker n m)) (c : ℕ) :
    atTick c ((ws.filterMap advance).map describe) = atTick (c+1) (ws.map describe) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    cases a with
    | done o q =>
      change atTick c ((ws.filterMap advance).map describe) =
        atTick (c+1) (⟨o,0,q⟩::ws.map describe)
      rw [ih]
      simp [atTick]
    | step f =>
      let z := describe (f ())
      change atTick c (z::(ws.filterMap advance).map describe) =
        atTick (c+1) (bill 1 [] z::ws.map describe)
      have e : (bill 1 [] z).ticks = c+1 ↔ z.ticks = c := by change 1+z.ticks = _ ↔ _; omega
      unfold atTick at *
      simp only [List.filter_cons,decide_eq_true_eq,e]
      split
      · rw [List.map_cons,List.map_cons,ih]
        rfl
      · exact ih

lemma online_eq (L : Rule (Fin m) n) (ws : List (Worker n m)) (js : List (Job n m))
    (c k : ℕ) (h : ∀ j, atTick j (ws.map describe) = atTick (c+j) js) :
    clock L js k c = (c+(online L k ws).1,(online L k ws).2) := by
  induction k generalizing ws c with
  | zero =>
    rw [clock,online,ready_now,h,Nat.add_zero,release]
  | succ k ih =>
    rw [clock,online,ready_now,h,Nat.add_zero,release]
    cases arrive L c js with
    | some => rfl
    | none =>
      have e := ih (ws.filterMap advance) (c+1) (fun j => by
        rw [ready_later,h,show c+(j+1) = c+1+j by omega])
      rw [e]
      dsimp only
      exact Prod.ext (by omega) rfl

/-- A scheduler using only the next slot and terminal buffers yields
the same stopping time and winner as the accounting clock. -/
theorem online_race (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (D : List (Rows n)) (k : ℕ) :
    let ws := D.map (fun d => spawn M s [d])
    let js := D.map (fun d => launch M s [d])
    online L k ws = clock L js k 0 ∧
    ∀ c, atTick c (ws.map describe) = atTick c js := by
  let ws := D.map (fun d => spawn M s [d])
  let js := D.map (fun d => launch M s [d])
  have eq : ws.map describe = js := by
    simp [ws,js,List.map_map,Function.comp_def,spawn_eq]
  refine ⟨?_,fun c => congrArg (atTick c) eq⟩
  have r := online_eq L ws js 0 k (fun j => by rw [eq,Nat.zero_add])
  simpa only [Nat.zero_add,Prod.eta] using r.symm

end PersistentPhylogeny.Run
