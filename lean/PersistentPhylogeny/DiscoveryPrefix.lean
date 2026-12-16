module

public import PersistentPhylogeny.Discovery
public import PersistentPhylogeny.EndpointPrefix

@[expose] public section

namespace PersistentPhylogeny.Discovery

open SparseGraph EndpointBank

lemma begin_at (t : Lists) (s : ℕ) : Frontier t s {s} (t s) := by
  refine ⟨Finset.mem_singleton_self _,?_,fun _ _ h => ⟨s,Finset.mem_singleton_self _,h⟩,?_⟩
  · intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact .refl _
  · intro x hx y a hy
    rw [Finset.mem_singleton.mp hx] at hy
    exact Or.inr hy

lemma complete_component (es : List Edge) (s : ℕ) (B : Seen)
    (h : Frontier (index es).1 s B []) (y : ℕ) :
    y ∈ B ↔ Path (Adjacent (index es).1) s y := by
  have step : ∀ x y, Adjacent (index es).1 x y → x ∈ B → y ∈ B := by
    rintro x z ⟨a,ha⟩ hx
    exact (h.pending x hx z a ha).resolve_right List.not_mem_nil
  have connected : ∀ x z, Path (Adjacent (index es).1) x z → (x ∈ B ↔ z ∈ B) := by
    intro x z p
    induction p with
    | refl => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | step e =>
      refine ⟨step _ _ e,step _ _ ?_⟩
      obtain ⟨a,ha⟩ := e
      rcases (index_spec es _ _ a).mp ha with ha | ha
      · exact ⟨a,(index_spec es _ _ a).mpr (Or.inr ha)⟩
      · exact ⟨a,(index_spec es _ _ a).mpr (Or.inl ha)⟩
  exact ⟨h.reach y,fun p => (connected s y p).mp h.root⟩

/-- Start at the first position of a chosen support. The start support
is listed once before any traversal edges, including on a singleton. -/
def explore (d : ℕ) (A : List Label) (a : Label) : Trace :=
  let t := buildGraph d A
  let s := a.left.lo
  let r := visit t.1 (2*(d+A.length)) {s} (t.1 s)
  ⟨r.seen,a::r.labels,t.2+r.work+2*d+2*A.length+10⟩

theorem discovery_order (d : ℕ) (A : List Label) (hd : Bounded d A) (a : Label) (ha : a ∈ A) :
    let r := explore d A a
    r.work ≤ 16+66*d+79*A.length ∧ r.labels.length ≤ 1+2*(d+A.length) ∧
    Grows A (fun y => y = a.left.lo) r.labels ∧
    (∀ y, y ∈ r.seen ↔ Path (SameLabel A) a.left.lo y) ∧
    ∀ y ∈ r.seen, ∃ b ∈ r.labels, b.has y := by
  let s := a.left.lo
  let es := (sparse d A).1
  let t := (index es).1
  let k := 2*(d+A.length)
  let r := visit t k {s} (t s)
  obtain ⟨hl,hb,hg,he⟩ := sparse_components d A hd
  have h₀ := reserve_step es ∅ s (Finset.notMem_empty _)
  rw [reserve_empty] at h₀
  have h₁ : reserve {s} es + (t s).length = 2*es.length := h₀
  have hk : unfinished es {s} (t s) ≤ k := h₁.trans_le (Nat.mul_le_mul_left _ hl)
  obtain ⟨hw,hn⟩ := visit_work es k {s} (t s) hk
  have hs : a.has s := Or.inl ⟨le_rfl,a.left.ordered⟩
  obtain ⟨hf,hp,hc⟩ := visit_correct es A s k {s} (t s) hg (begin_at _ _) hk
    (fun y => y = s ∨ a.has y) (fun y hy => Or.inl (Finset.mem_singleton.mp hy))
  change es.length ≤ _ at hl
  change r.work ≤ 2+13*k+5*reserve {s} es at hw
  change r.labels.length ≤ k at hn
  refine ⟨?_,?_,⟨ha,⟨s,rfl,hs⟩,hp⟩,fun y => (complete_component es s _ hf y).trans (he _ _),?_⟩
  · change (buildGraph d A).2+r.work+2*d+2*A.length+10 ≤ _
    unfold k at hw
    omega
  · change (a::r.labels).length ≤ 1+k
    rw [List.length_cons]
    omega
  · intro y hy
    change ∃ b ∈ a::r.labels, b.has y
    rcases hc y hy with (h | h) | ⟨b,hb',hby⟩
    · exact ⟨a,List.mem_cons_self,h.symm ▸ hs⟩
    · exact ⟨a,List.mem_cons_self,h⟩
    · exact ⟨b,List.mem_cons_of_mem _ hb',hby⟩

def select (d : ℕ) (A : List Label) (a : Label) : Option ℕ × ℕ :=
  let r := explore d A a
  let h := EndpointBank.find d r.labels
  (h.1,r.work+h.2+2)

theorem discovery_prefix (d : ℕ) (A : List Label) (hd : Bounded d A) (a : Label) (ha : a ∈ A) :
    let ls := (explore d A a).labels
    let out := select d A a
    out.2 ≤ 1198+2378*d+2351*A.length ∧
    Grows A (fun y => y = a.left.lo) ls ∧
    (∀ y, Path (SameLabel A) a.left.lo y → ∃ b ∈ ls, b.has y) ∧
    (match out.1 with
     | none => ∀ i, 0 < i → i ≤ ls.length → 1 < gaps ls i 0 d
     | some j => j < ls.length ∧ gaps ls (j+1) 0 d ≤ 1 ∧
         ∀ i, 0 < i → i ≤ j → 1 < gaps ls i 0 d) := by
  obtain ⟨hw,hl,hg,hc,hp⟩ := discovery_order d A hd a ha
  obtain ⟨hb,he⟩ := endpoint_prefix d (explore d A a).labels
  refine ⟨?_,hg,fun y hy => hp y ((hc y).mpr hy),he⟩
  change (explore d A a).work+(EndpointBank.find d (explore d A a).labels).2+2 ≤ _
  omega

end PersistentPhylogeny.Discovery
