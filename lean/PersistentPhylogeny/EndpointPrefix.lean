module

public import PersistentPhylogeny.EndpointSweep

@[expose] public section

/-! Removing the unit-gap delimiters in one trim leaves at most four
endpoints per label. The resulting list is used directly by firstPrefix. -/
namespace PersistentPhylogeny.EndpointBank

open SparseGraph Intervals

lemma clip (k a b : ℕ) (es : List Mark) (z : ℤ) :
    Count a b (trim 0 k es z).rest ≤ Count a (min b k) es := by
  induction es generalizing z with
  | nil => exact le_rfl
  | cons e es ih =>
    have h := ih (z + bump e 0)
    rw [trim]
    unfold Count at h ⊢
    cases he : keep 0 k e with
    | true =>
      simp only [↓reduceIte]
      have hk : e.tag < k := (show 0 ≤ e.tag ∧ e.tag < k from of_decide_eq_true he).2
      simp only [List.filter_cons,keep,decide_eq_true_eq,lt_min_iff,and_iff_left hk]
      by_cases h1 : a ≤ e.tag ∧ e.tag < b <;> simp [h1] <;> omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      split
      · rw [List.length_cons]
        omega
      · exact h

def sorted (d : ℕ) (ls : List Label) := events 0 ls.length 0 d ls

lemma sorted_length (d : ℕ) (ls : List Label) :
    (sorted d ls).length ≤ d+4*ls.length := by
  rw [sorted,events,emit_length]
  have hl := total_bound Span.lo 0 ls 0 d
  have hr := total_bound Span.hi 0 ls 0 d
  omega

def prepared (d : ℕ) (ls : List Label) := trim 0 ls.length (sorted d ls) 0

lemma prepared_sparse (d : ℕ) (ls : List Label) :
    Sparse 0 ls.length (prepared d ls).rest := by
  refine ⟨(trim_count 0 ls.length (sorted d ls) 0).2.1,?_⟩
  intro a b _
  refine (clip _ _ _ _ _).trans ?_
  rw [sorted,events,emit_count _ _ _ _ _ _ _ (min_le_right _ _)]
  have hl := window_bound Span.lo 0 ls 0 d a (min b ls.length)
  have hr := window_bound Span.hi 0 ls 0 d a (min b ls.length)
  omega

theorem endpoint_encoding (d : ℕ) (ls : List Label) :
    let r := prepared d ls
    Ordered 0 ls.length r.rest (fun _ => 0) ∧ Sparse 0 ls.length r.rest ∧
      r.visits ≤ d+4*ls.length ∧ ∀ i ≤ ls.length, misses r.rest r.lead i = gaps ls i 0 d := by
  have ho : Ordered 0 ls.length (sorted d ls) (fun _ => 0) := by
    rw [sorted]
    have hv := valid_events 0 ls.length 0 d ls
    rw [depth_zero] at hv
    exact hv
  obtain ⟨h,e⟩ := trim_correct (le_refl 0) (le_refl ls.length) _ _ ho
  have hsh : shift (fun _ => 0) 0 = fun _ => 0 := by funext i; simp [shift]
  rw [hsh] at h
  refine ⟨h,prepared_sparse _ _,
    (trim_cost _ _ _ _).trans_le (sorted_length d ls),?_⟩
  intro i hi
  have eq := e i (Nat.zero_le _) hi
  simp only [shift,sub_zero,weight,↓reduceIte] at eq
  have hz := raw_gaps ls i ls.length 0 d
  rw [depth_zero] at hz
  exact eq.symm.trans hz

/-- Each endpoint is read once from its bucket and written as a mark.
The row counter pays for opening two bucket lists and advancing one
position. The trim and selection counters include their failed tests. -/
def find (d : ℕ) (ls : List Label) : Option ℕ × ℕ :=
  let k := ls.length
  let l := collect Span.lo 0 ls
  let r := collect Span.hi 0 ls
  let es := emit l.1 r.1 k 0 d
  let t := trim 0 k es 0
  let v := firstPrefix k t.rest t.lead
  (v.1,l.2+r.2+2*k+12*d+8*es.length+20*t.visits+32*v.2+10)

theorem endpoint_prefix (d : ℕ) (ls : List Label) :
    let out := find d ls
    out.2 ≤ 44+40*d+1136*ls.length ∧
    (match out.1 with
     | none => ∀ i, 0 < i → i ≤ ls.length → 1 < gaps ls i 0 d
     | some j => j < ls.length ∧ gaps ls (j+1) 0 d ≤ 1 ∧
         ∀ i, 0 < i → i ≤ j → 1 < gaps ls i 0 d) := by
  let t := prepared d ls
  let v := firstPrefix ls.length t.rest t.lead
  obtain ⟨ho,hs,hc,he⟩ := endpoint_encoding d ls
  obtain ⟨hw,hv⟩ := prefix_result ls.length t.rest t.lead ho hs
  refine ⟨?_,?_⟩
  · change (collect Span.lo 0 ls).2+(collect Span.hi 0 ls).2+2*ls.length+12*d+
      8*(sorted d ls).length+20*t.visits+32*v.2+10 ≤ _
    change v.2 ≤ 1+31*ls.length at hw
    change t.visits ≤ _ at hc
    rw [collect_cost,collect_cost]
    have := sorted_length d ls
    omega
  · have eq : (find d ls).1 = v.1 := rfl
    rw [eq]
    cases hp : v.1 with
    | none =>
      rw [show (firstPrefix ls.length t.rest t.lead).1 = none from hp] at hv
      intro i hi hl
      rw [← he i hl]
      exact hv i hi hl
    | some j =>
      rw [show (firstPrefix ls.length t.rest t.lead).1 = some j from hp] at hv
      obtain ⟨_,hlt,hh,hf⟩ := (show First t.rest t.lead 0 ls.length j from hv)
      refine ⟨hlt,?_,?_⟩
      · rw [← he _ hlt]
        exact hh
      · intro i hi hj
        rw [← he i (by omega)]
        exact hf i hi hj

end PersistentPhylogeny.EndpointBank
