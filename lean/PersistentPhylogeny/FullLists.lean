module

public import PersistentPhylogeny.FullGains

@[expose] public section

namespace PersistentPhylogeny.Expanded

open scoped Classical

def shift (t i : ℕ) := i-t
def capRank (t i : ℕ) := if i < 3 then 0 else if i < t then 1 else 2

lemma shifted (t d : ℕ) (h : 0 < d) : chart (t+d) d (shift t) := by
  unfold chart shift
  exact ⟨by intros; omega,by intros; omega,fun i hi => ⟨t+i,by omega,by omega⟩⟩

lemma px (t w : ℕ) (h : t+2 ≤ w) : pull w (shift t) [0,1] = X t := by
  ext i
  simp only [pull,Set.mem_ofPred_eq,shift,X,below,List.mem_cons,List.not_mem_nil,or_false]
  omega

lemma py (t w : ℕ) (h : t+3 ≤ w) : pull w (shift t) [1,2] = Y t := by
  ext i
  simp only [pull,Set.mem_ofPred_eq,shift,Y,pair,List.mem_cons,List.not_mem_nil,or_false]
  omega

lemma pz (t w : ℕ) (h : t+4 ≤ w) : pull w (shift t) [2,3] = Z t := by
  ext i
  simp only [pull,Set.mem_ofPred_eq,shift,Z,pair,List.mem_cons,List.not_mem_nil,or_false]
  omega

lemma py' (t : ℕ) : pull (t+4+3) (shift t) [5,6] = Y (t+4) := by
  ext i
  simp only [pull,Set.mem_ofPred_eq,shift,Y,pair,List.mem_cons,List.not_mem_nil,or_false]
  omega

lemma nil_ok : Compatible [] := by simp [Compatible]

lemma compat_cons {A : Mask} {r : Columns} (h : Compatible r)
    (f : ∀ B ∈ r, B ⊆ A ∨ Separate B A) : Compatible (A::r) := by
  intro B hb C hc
  rcases List.mem_cons.mp hb with rfl | hb'
  · rcases List.mem_cons.mp hc with rfl | hc'
    · exact Or.inl (fun _ e => e)
    · rcases f _ hc' with hs | hs
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr (fun i hi he => hs i he hi))
  · rcases List.mem_cons.mp hc with rfl | hc'
    · exact (f _ hb').imp_right Or.inr
    · exact h _ hb' _ hc'

lemma reds_ok (r : Bool) : Compatible (reds r) := by
  cases r
  · exact nil_ok
  · exact compat_cons nil_ok (by simp)

lemma mid_ok (r : Bool) (k : ℕ) : Compatible (middleOf (layers r k)).red := by
  apply compat_cons (reds_ok r)
  intro B hb
  left
  intro i hi
  have a : i < width k := ((layers_block r k).1 _ (List.mem_append_right _ hb)).1 _ hi
  change i < width k+2
  omega

lemma side_ok (k : ℕ) : Compatible (side (J k)).red := by
  apply compat_cons (mid_ok true k)
  intro B hb
  right
  intro i hi e
  change i = width k+2 at e
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.ne_of_lt (show i < width k+2 from hi) e
  · have le : i < width k := ((layers_block true k).1 _ (List.mem_append_right _ hb)).1 _ hi
    omega

lemma dominated_x (r : Bool) (k : ℕ) {b : Columns} (h : X (width k) ∈ b) :
    Dominated (bank r k) b := by
  intro A ha
  have m : ∀ i ∈ A, i < width k := (all_proper (layers_block r k) ha).1
  exact ⟨_,h,fun i hi => Nat.lt_trans (m _ hi) (by omega),
    width k,by change width k < width k+2; omega,fun hi => Nat.lt_irrefl _ (m _ hi)⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

lemma top_list (r : Bool) (k : ℕ) :
    Choices (!r) (above (layers r k)) [X (width k),Z (width k)] := by
  let t := width k
  have hx := px t (t+4) (by omega)
  have hy := py t (t+4) (by omega)
  have hz := pz t (t+4) le_rfl
  refine ⟨reds_ok r,4,shift t,bank r k,[[0,1],[1,2],[2,3]],[],[[0,1],[2,3]],
    shifted t 4 (by decide),by decide,?_,?_,?_,?_,?_⟩
  · change bank r k++[X t,Y t,Z t] = bank r k++[pull (t+4) (shift t) [0,1],
      pull (t+4) (shift t) [1,2],pull (t+4) (shift t) [2,3]]
    rw [hx,hy,hz]
  · apply dominated_x
    exact List.mem_cons.mpr (Or.inl hx.symm)
  · cases r <;> rfl
  · cases r <;> decide
  · change [X t,Z t] = [pull (t+4) (shift t) [0,1],pull (t+4) (shift t) [2,3]]
    rw [hx,hz]

lemma active_mid (k : ℕ) :
    Choices true (middleOf (F k)) [Y (width k)] := by
  let t := width k
  have hx := px t (t+3) (by omega)
  have hy := py t (t+3) le_rfl
  refine ⟨mid_ok false k,3,shift t,bank false k,[[0,1],[1,2]],[[0,1]],[[1,2]],
    shifted t 3 (by decide),by decide,?_,?_,?_,by decide,?_⟩
  · change bank false k++[X t,Y t] = bank false k++[pull (t+3) (shift t) [0,1],
      pull (t+3) (shift t) [1,2]]
    rw [hx,hy]
  · exact dominated_x _ _ (List.mem_cons.mpr (Or.inl hx.symm))
  · exact congrArg (fun A => [A]) hx.symm
  · exact congrArg (fun A => [A]) hy.symm

lemma ordinary_mid (k : ℕ) :
    Choices false (middleOf (J k)) [X (width k),Y (width k)] := by
  let t := width k
  have hx := px t (t+3) (by omega)
  have hy := py t (t+3) le_rfl
  refine ⟨mid_ok true k,3,shift t,bank true k,[[0,1],[1,2]],[],[[0,1],[1,2]],
    shifted t 3 (by decide),by decide,?_,?_,rfl,by decide,?_⟩
  · change bank true k++[X t,Y t] = bank true k++[pull (t+3) (shift t) [0,1],
      pull (t+3) (shift t) [1,2]]
    rw [hx,hy]
  · exact dominated_x _ _ (List.mem_cons.mpr (Or.inl hx.symm))
  · change [X t,Y t] = [pull (t+3) (shift t) [0,1],pull (t+3) (shift t) [1,2]]
    rw [hx,hy]

lemma small_pair (i j w : ℕ) (hi : i < w) (hj : j < w) :
    pull w id [i,j] = pair i j := by
  ext x
  simp only [pull,Set.mem_ofPred_eq,id_eq,pair,List.mem_cons,List.not_mem_nil,or_false]
  omega

lemma side_list (k : ℕ) :
    ∃ A B, A ∈ (J k).black ∧ B ∈ (J k).black ∧
      Choices false (side (J k)) [A,B,Y (width k)] := by
  cases k with
  | zero =>
    refine ⟨pair 0 1,pair 2 3,List.mem_cons_self,by simp [J,layers,bank,base],
      side_ok 0,7,id,[],[[0,1],[0,3],[2,3],[5,6]],[],[[0,1],[2,3],[5,6]],
      ⟨fun _ h => h,fun _ _ h _ => h,fun i hi => ⟨_,hi,rfl⟩⟩,
      by decide,?_,by simp [Dominated],rfl,by decide,?_⟩
    · change [pair 0 1,pair 0 3,pair 2 3,pair 5 6] =
        [pull 7 id [0,1],pull 7 id [0,3],pull 7 id [2,3],pull 7 id [5,6]]
      rw [small_pair 0 1 7 (by decide) (by decide),small_pair 0 3 7 (by decide) (by decide),
        small_pair 2 3 7 (by decide) (by decide),small_pair 5 6 7 (by decide) (by decide)]
    · change [pair 0 1,pair 2 3,pair 5 6] =
        [pull 7 id [0,1],pull 7 id [2,3],pull 7 id [5,6]]
      rw [small_pair 0 1 7 (by decide) (by decide),small_pair 2 3 7 (by decide) (by decide),
        small_pair 5 6 7 (by decide) (by decide)]
  | succ k =>
    let t := width k
    have he : width (k+1) = t+4 := by unfold t width; omega
    have hx := px t (t+4+3) (by omega)
    have hy := py t (t+4+3) (by omega)
    have hz := pz t (t+4+3) (by omega)
    refine ⟨X t,Z t,by simp [J,layers,bank,t],by simp [J,layers,bank,t],
      side_ok _,7,shift t,bank true k,[[0,1],[1,2],[2,3],[5,6]],[],[[0,1],[2,3],[5,6]],
      ?_,by decide,?_,?_,rfl,by decide,?_⟩
    · change chart (width (k+1)+3) 7 (shift t)
      rw [he]
      exact shifted t 7 (by decide)
    · simp only [ColumnsOf,List.map_cons,List.map_nil,side,J,layers,bank,he,List.append_assoc,
        List.cons_append,List.nil_append]
      rw [hx,hy,hz,py']
    · apply dominated_x
      change X t ∈ ColumnsOf (width (k+1)+3) (shift t) _
      rw [he]
      exact List.mem_cons.mpr (Or.inl hx.symm)
    · simp only [ColumnsOf,List.map_cons,List.map_nil,side,J,layers,he]
      rw [hx,hz,py']

lemma cap_list (k : ℕ) :
    Choices false (K k) [below (width k),star (width k)] := by
  let t := width k
  have h : 4 ≤ t := by unfold t width; omega
  have hs : pull (t+1) (capRank t) [1,2] = star t := by
    ext i
    simp only [pull,Set.mem_ofPred_eq,star,List.mem_cons,List.not_mem_nil,or_false,capRank]
    split_ifs <;> simp <;> omega
  have ht : pull (t+1) (capRank t) [0,1] = below t := by
    ext i
    simp only [pull,Set.mem_ofPred_eq,below,List.mem_cons,List.not_mem_nil,or_false,capRank]
    split_ifs <;> simp <;> omega
  refine ⟨nil_ok,3,capRank t,bank true k,[[1,2],[0,1]],[],[[0,1],[1,2]],?_,by decide,
    ?_,?_,rfl,by decide,?_⟩
  · change chart (t+1) 3 (capRank t)
    refine ⟨?_,?_,?_⟩
    · intro i hi
      unfold capRank
      split_ifs <;> omega
    · intro i j le hj
      unfold capRank
      split_ifs <;> omega
    · intro i hi
      have a : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases a with rfl | rfl | rfl
      · exact ⟨0,by omega,rfl⟩
      · exact ⟨3,by omega,by unfold capRank; split_ifs <;> omega⟩
      · exact ⟨t,by omega,by unfold capRank; split_ifs <;> omega⟩
  · change bank true k++[star t,below t] = bank true k++[pull (t+1) (capRank t) [1,2],
      pull (t+1) (capRank t) [0,1]]
    rw [hs,ht]
  · intro A ha
    obtain ⟨hl,⟨i,hi,ne⟩,_⟩ := all_proper (layers_block true k) ha
    exact ⟨below t,List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl ht.symm)),hl,i,hi,ne⟩
  · change [below t,star t] = [pull (t+1) (capRank t) [0,1],pull (t+1) (capRank t) [1,2]]
    rw [hs,ht]

end PersistentPhylogeny.Expanded
