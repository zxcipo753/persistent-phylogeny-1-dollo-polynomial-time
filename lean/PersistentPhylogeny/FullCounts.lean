module

public import PersistentPhylogeny.FullLists

@[expose] public section

namespace PersistentPhylogeny.Expanded

open Counterexamples
open scoped Classical

variable {a : Bool} {g h l v : Full} {x y z : Mask} {i j k : ℕ}

lemma one_call (b : Block g) (c : Choices a g [x]) (d : Gain g x h)
    (p : Fails a h i) : Fails a g (i+1) := by
  have hr := Fails.node [⟨x,h,i⟩] b c (by simpa using d) (by simpa using p)
  simpa using hr

lemma two_calls (b : Block g) (c : Choices a g [x,y])
    (d : Gain g x h) (e : Gain g y l)
    (p : Fails a h i) (q : Fails a l j) : Fails a g (i+j+1) := by
  have hr := Fails.node [⟨x,h,i⟩,⟨y,l,j⟩] b c (by simp [d,e]) (by simp [p,q])
  simpa using hr

lemma three_calls (b : Block g) (c : Choices a g [x,y,z])
    (d : Gain g x h) (e : Gain g y l) (f : Gain g z v)
    (p : Fails a h i) (q : Fails a l j) (r : Fails a v k) :
    Fails a g (i+(j+k)+1) := by
  have hr := Fails.node [⟨x,h,i⟩,⟨y,l,j⟩,⟨z,v,k⟩] b c (by simp [d,e,f]) (by simp [p,q,r])
  simpa [Nat.add_assoc] using hr

lemma active_base : Fails true (F 0) 1 := by
  refine Fails.literal [[0,1],[0,2],[1,3],[2,3]] [] (by decide) ?_ rfl ?_
  · change [pair 0 1,pair 0 2,pair 1 3,pair 2 3] =
      [pull 4 id [0,1],pull 4 id [0,2],pull 4 id [1,3],pull 4 id [2,3]]
    rw [small_pair 0 1 4 (by decide) (by decide),small_pair 0 2 4 (by decide) (by decide),
      small_pair 1 3 4 (by decide) (by decide),small_pair 2 3 4 (by decide) (by decide)]

  · exact Search.no_children (a := true) (g := Search.seed false)
      (Search.transition_table false).1 4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma ordinary_base : Fails false (J 0) 5 := by
  refine Fails.literal [[0,1],[0,3],[2,3]] [[0,1,2]] (by decide) ?_ ?_ ?_
  · change [pair 0 1,pair 0 3,pair 2 3] =
      [pull 4 id [0,1],pull 4 id [0,3],pull 4 id [2,3]]
    rw [small_pair 0 1 4 (by decide) (by decide),small_pair 0 3 4 (by decide) (by decide),
      small_pair 2 3 4 (by decide) (by decide)]
  · have he : pull 4 id [0,1,2] = below 3 := by
      ext x
      simp only [pull,id_eq,Set.mem_ofPred_eq,below,List.mem_cons,List.not_mem_nil,or_false]
      omega
    exact congrArg (fun A => [A]) he.symm
  · change Search.flat false 4 [Search.stuck] = (false,5)
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := Search.ordinary_children
    have hright : Search.flat false 3 [Search.plain [3,9] [3,7]] = (false,3) := by
      rw [Search.flat_succ,Search.flatExpand,h₂]
      simp only [List.map_cons,List.map_nil,Search.alternatives,Search.conjunction,
        Search.no_children h₃ 1,Search.no_children h₄ 1,Bool.false_eq_true,↓reduceIte]
    rw [Search.flat_succ,Search.flatExpand,h₀]
    simp only [List.map_cons,List.map_nil,Search.alternatives,Search.conjunction,
      Search.no_children h₁ 2,hright,Bool.false_eq_true,↓reduceIte]

lemma recur_active (k n : ℕ) (p : Fails true (F k) n) :
    Fails true (F (k+1)) (2*n+2) := by
  have h : Block (F k) := layers_block false k
  have z := one_call (mid_block h) (active_mid k) (middle_y h) p
  have r := two_calls (above_block h) (top_list false k) (gain_x h) (gain_z h) p z
  rw [F,layer_succ,show 2*n+2 = n+(n+1)+1 by omega]
  exact r

lemma split_mem {b : Columns} (m : x ∈ b) : ∃ p q, b = p++x::q := by
  induction b with
  | nil => contradiction
  | cons y b ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨[],b,rfl⟩
    · obtain ⟨p,q,rfl⟩ := ih m
      exact ⟨y::p,q,rfl⟩

lemma old_failure (h : Block g) (m : x ∈ g.black) :
    ∃ v, Gain (side g) x v ∧ Fails false v 1 := by
  obtain ⟨p,q,e⟩ := split_mem m
  obtain ⟨d,b⟩ := side_bad h e
  exact ⟨_,d,.crossing b⟩

lemma recur_ordinary (k n : ℕ) (p : Fails false (J k) n) :
    Fails false (J (k+1)) (3*n+5) := by
  have h : Block (J k) := layers_block true k
  obtain ⟨A,B,ha,hb,c⟩ := side_list k
  obtain ⟨_,da,pa⟩ := old_failure h ha
  obtain ⟨_,db,pb⟩ := old_failure h hb
  have s := three_calls (side_block h) c da db (side_y h) pa pb p
  have z := two_calls (mid_block h) (ordinary_mid k) (middle_x h) (middle_y h) s p
  have r := two_calls (above_block h) (top_list true k) (gain_x h) (gain_z h) p z
  rw [J,layer_succ,show 3*n+5 = n+(1+(1+n)+1+n+1)+1 by omega]
  exact r

def ordinaryCalls : ℕ → ℕ
  | 0 => 5
  | n+1 => 3*ordinaryCalls n+5

lemma all_active (k : ℕ) : Fails true (F k) (activeCalls k) := by
  induction k with
  | zero => exact active_base
  | succ k ih => exact recur_active _ _ ih

lemma all_ordinary (k : ℕ) :
    Fails false (J k) (ordinaryCalls k) ∧ 2^k ≤ ordinaryCalls k := by
  induction k with
  | zero => exact ⟨ordinary_base,by decide⟩
  | succ k ih =>
    refine ⟨recur_ordinary _ _ ih.1,?_⟩
    have := ih.2
    rw [ordinaryCalls,pow_succ]
    omega

theorem expanded_active (k : ℕ) :
    Fails true (F 0) 1 ∧ Fails true (F (k+1)) (2*activeCalls k+2) ∧
    Fails true (F k) (3*2^k-2) ∧
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (Search.cycleData k) := by
  rw [← activeCalls_closed_form]
  exact ⟨active_base,all_active (k+1),all_active k,Search.cycle_impossible k⟩

theorem expanded_ordinary (k : ℕ) :
    HasZeroRootPersistentTree (5+4*k) (5+3*k) (Search.data k) ∧
    FailedTrial false (K k) (star (width k)) (ordinaryCalls k) ∧
    2^k ≤ ordinaryCalls k ∧ ordinaryCalls 0 = 5 ∧
    Search.initialTrial false 3 (Search.readAll (Search.data 0)) [24] = (false,5) := by
  obtain ⟨p,h⟩ := all_ordinary k
  exact ⟨Kk_feasible_all_k k,⟨cap_block k,_,_,cap_list k,
    List.mem_cons_of_mem _ List.mem_cons_self,cap_gain k,p⟩,h,rfl,(Search.ordinary_seed_count 0).1⟩

end PersistentPhylogeny.Expanded
