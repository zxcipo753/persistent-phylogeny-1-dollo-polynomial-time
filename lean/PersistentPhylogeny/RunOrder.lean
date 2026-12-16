module

public import PersistentPhylogeny.RunLabels

@[expose] public section

namespace PersistentPhylogeny.Run

open Hereditary SparseGraph Discovery
open scoped Classical

variable {n m : ℕ} {M : Bank n m} {s : Store n m} {W : Rows n} {A : List Label}
  {u : Layout n}

def sequence (u : Layout n) (M : Bank n m) (F : Rows m) :=
  let A := table u M F
  match A with
  | [] => []
  | z::_ => (explore n A z).labels.map (payload M)

lemma rank_on (u : Layout n) {y : ℕ} (h : y < n) : ∃ x, u.rank x = y :=
  ⟨u.order.symm ⟨y,h⟩,by simp [Layout.rank]⟩

lemma hit_rank (hb : Bounded n A) {a : Label} (ha : a ∈ A) {y : ℕ} (hy : a.has y) :
    y < n :=
  hy.elim (fun h => h.2.trans_lt (hb a ha).1) (fun h => h.2.trans_lt (hb a ha).2)

lemma follows {root : ℕ} {f : ℕ → Prop} {ls : List Label}
    (g : Grows A f ls) (p : ∀ x, f x → Path (SameLabel A) root x) :
    ∀ a ∈ ls, a ∈ A ∧ ∀ y, a.has y → Path (SameLabel A) root y := by
  induction ls generalizing f with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,⟨x,hx,hy⟩,hg⟩ := g
    have h : ∀ y, a.has y → Path (SameLabel A) root y :=
      fun y h' => .trans (p _ hx) (.step ⟨a,ha,hy,h'⟩)
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨ha,h⟩
    · exact ih hg (fun y h' => h'.elim (p y) (h y)) b hb

lemma growth_chain (u : Layout n) (hb : Bounded n A)
    (hc : ∀ z ∈ A, Local M s W (payload M z) ∧
      ∀ x, z.has (u.rank x) → x ∈ payload M z)
    (l : List Label) (f : ℕ → Prop) (g : Grows A f l)
    (pre : List (Rows n)) (a : Chain M s W pre)
    (hf : ∀ x, f (u.rank x) → x ∈ cover pre) :
    Chain M s W (pre ++ l.map (payload M)) := by
  induction l generalizing pre f with
  | nil => simpa using a
  | cons z l ih =>
    obtain ⟨hz,⟨y,hy,ht⟩,gg⟩ := g
    obtain ⟨x,rfl⟩ := rank_on u (hit_rank hb hz ht)
    obtain ⟨h₁,h₂⟩ := hc _ hz
    let T := payload M z
    have step : Chain M s W (pre++[T]) := by
      refine ⟨?_,?_⟩
      · intro d hd
        rcases List.mem_append.mp hd with h | h
        · exact a.1 _ h
        · have e : d = T := by simpa using h
          exact e.symm ▸ h₁
      · intro p d q e hp
        induction q using snocInduction with
        | nil =>
          obtain ⟨rfl,rfl⟩ := snoc_eq e
          exact ⟨x,Finset.mem_inter.mpr ⟨hf x hy,h₂ _ ht⟩⟩
        | snoc q r _ =>
          have he : pre ++ [T] = (p ++ d::q) ++ [r] := by simpa using e
          have eq : pre = p ++ d::q := (snoc_eq he).1
          exact a.2 _ _ _ eq hp
    have cont := ih _ gg (pre++[T]) step (by
      intro v hv
      rw [cover_add]
      exact Finset.mem_union.mpr (hv.imp (hf v) (h₂ v)))
    simpa only [List.map_cons,List.append_assoc,List.singleton_append,T] using cont

lemma sequence_order (u : Layout n) (b : Base M s) (o : OpenNode M s W)
    (fit : FitsInput u M s.live) :
    Order M s W (sequence u M (assigned M s W)) := by
  let F := assigned M s W
  let A := table u M F
  have pos : ∀ i ∈ F, (support M i).Nonempty :=
    fun i hi => (Local.ne b o (T := support M i) ⟨i,hi,rfl⟩).1
  have input : FitsInput u M F := fun h i hi => fit h i (Finset.mem_filter.mp hi).1
  obtain ⟨hb,_,hc,hp⟩ := input_labels u M F input pos
  have he : ∃ z l, A = z::l := by
    obtain ⟨i,hi⟩ := o.2.1
    obtain ⟨x,hx⟩ := pos i hi
    obtain ⟨z,hz,_⟩ := (labels_spec u (support M i) i.val (pos i hi)
      (fun h => input h i hi)).2.2.2 x hx
    have ha : z ∈ A := List.mem_flatMap.mpr ⟨i,(ids_mem _ _).mpr hi,hz⟩
    cases eq : A with
    | nil => rw [eq] at ha; contradiction
    | cons z l => exact ⟨z,l,rfl⟩
  obtain ⟨z,l,eq⟩ := he
  have hz : z ∈ A := by rw [eq]; exact List.mem_cons_self
  let r := explore n A z
  let y := z.left.lo
  obtain ⟨_,_,hg,hr,hf⟩ := discovery_order n A hb z hz
  have defn : sequence u M F = r.labels.map (payload M) := by
    have hA : table u M F = z :: l := eq
    unfold sequence
    simp only [hA]
    rw [← eq]
  change Order M s W (sequence u M F)
  rw [defn]
  have hfollow := follows (root := y) hg (fun x h => h.symm ▸ Path.refl y)
  have cc : ∀ a ∈ A, Local M s W (payload M a) ∧
      ∀ x, a.has (u.rank x) → x ∈ payload M a :=
    fun a ha => ⟨(hc a ha).1,(hc a ha).2⟩
  refine ⟨?_,by simp [r,explore],?_⟩
  · let t := buildGraph n A
    let f := visit t.1 (2*(n+A.length)) {y} (t.1 y)
    change Grows A (fun x => x = y) (z::f.labels) at hg
    have start : Chain M s W [payload M z] := by
      refine ⟨by simpa using (cc _ hz).1,?_⟩
      intro p d q h hn
      have hl := congrArg List.length h
      rw [List.length_append,List.length_cons,List.length_cons,List.length_nil] at hl
      cases p with
      | nil => exact (hn rfl).elim
      | cons => rw [List.length_cons] at hl; omega
    have step := growth_chain u hb cc f.labels (fun x => x = y ∨ z.has x)
      hg.2.2 [payload M z] start (by
        intro x hx
        refine in_cover.mpr ⟨_,List.mem_cons_self,(cc _ hz).2 _ ?_⟩
        exact hx.elim (fun h => h.symm ▸ (show z.has y from Or.inl ⟨le_rfl,z.left.ordered⟩)) id)
    exact step
  · rintro _ ⟨i,hi,rfl⟩ ⟨x,hx⟩ v hv
    obtain ⟨hc',hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨d,hd,hxd⟩ := in_cover.mp hc'
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hm,reach⟩ := hfollow _ ha
    obtain ⟨j,hj,ej⟩ := (hc _ hm).1
    have ha' : a.has a.left.lo := Or.inl ⟨le_rfl,a.left.ordered⟩
    obtain ⟨w,ew⟩ := rank_on u (hit_rank hb hm ha')
    have hw := (hc _ hm).2 w (by rw [ew]; exact ha')
    rw [ej] at hw hxd
    have hpath : Path (SameLabel A) y (u.rank w) := by rw [ew]; exact reach _ ha'
    have path := hpath.trans ((hp j hj w hw x hxd).trans (hp i hi x hx' v hv))
    obtain ⟨a',ha',hb'⟩ := hf _ ((hr _).mpr path)
    exact in_cover.mpr ⟨_,List.mem_map.mpr ⟨a',ha',rfl⟩,
      (hc _ (hfollow _ ha').1).2 v hb'⟩

def prepare (u : Layout n) (M : Bank n m) (s : Store n m) (W : Rows n) :=
  propose s W (sequence u M (assigned M s W))

lemma prepare_ok (u : Layout n) (b : Base M s) (o : OpenNode M s W)
    (fit : FitsInput u M s.live) :
    Refinements M s (prepare u M s W) :=
  proposals M s W _ b o (sequence_order u b o fit)

end PersistentPhylogeny.Run
