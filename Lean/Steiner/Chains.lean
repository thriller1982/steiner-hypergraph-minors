module
public import Steiner.Marks
public import Mathlib.Data.List.Chain

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C L R : Finset V}

def Overlap (A B : Finset V) : Prop := (A ∩ B).Nonempty

theorem overlap_symm {A B : Finset V} (h : Overlap A B) : Overlap B A := by
  simpa [Overlap,inter_comm] using h

theorem overlap_singleton_right {A : Finset V} {x : V} :
    Overlap A {x} ↔ x ∈ A := by
  unfold Overlap
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h
    have eq := mem_singleton.mp (mem_inter.mp hy).2
    simpa [eq] using (mem_inter.mp hy).1
  · intro hx
    exact ⟨x,mem_inter.mpr ⟨hx,mem_singleton_self x⟩⟩

/-- The list contains only real edges. L and R are external sentinels. -/
def EdgeChain (H : Hypergraph V) (C L R : Finset V) (l : List (Finset V)) : Prop :=
  (∀ e ∈ l, e ∈ H ∧ e ⊆ C) ∧ List.IsChain Overlap (L :: l ++ [R])

theorem chain_empty {A B : Finset V} (h : Overlap A B) :
    EdgeChain H C A B [] := by
  simp [EdgeChain, h]

theorem chain_extend_to_vertex {x y : V} {e : Finset V} {l : List (Finset V)}
    (h : EdgeChain H C L {x} l) (he : e ∈ H) (heC : e ⊆ C)
    (hx : x ∈ e) (hy : y ∈ e) :
    EdgeChain H C L {y} (l ++ [e]) := by
  have hc : List.IsChain Overlap ((L :: l) ++ [{x}]) := h.2
  obtain ⟨hp, _, hb⟩ := List.isChain_append.mp hc
  refine ⟨?_, ?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with hfl | hfe
    · exact h.1 f hfl
    · have eq : f = e := by simpa using hfe
      simpa [eq] using And.intro he heC
  · change List.IsChain Overlap (((L :: l) ++ [e]) ++ [{y}])
    rw [List.append_assoc]
    apply hp.append
    · apply List.isChain_pair.mpr
      exact overlap_singleton_right.mpr hy
    · intro a ha b hbe
      have hbe' : e = b := by simpa using hbe
      subst b
      have hax : Overlap a {x} := hb a ha {x} (by simp)
      exact ⟨x, mem_inter.mpr ⟨overlap_singleton_right.mp hax,hx⟩⟩

theorem chain_retarget {x : V} {l : List (Finset V)}
    (h : EdgeChain H C L {x} l) (hx : x ∈ R) :
    EdgeChain H C L R l := by
  have hc : List.IsChain Overlap ((L :: l) ++ [{x}]) := h.2
  obtain ⟨hp, _, hb⟩ := List.isChain_append.mp hc
  refine ⟨h.1, ?_⟩
  apply hp.append (List.isChain_singleton R)
  intro a ha b hb'
  have eq : R = b := by simpa using hb'
  subst b
  exact ⟨x, mem_inter.mpr ⟨overlap_singleton_right.mp (hb a ha {x} (by simp)),hx⟩⟩

/-- Connectivity implies existence of a chain inside the induced region.
The argument uses the connected cut property, not the ambient 2-section. -/
theorem exists_chain (hC : Connected H C) (hL : (C ∩ L).Nonempty)
    (hR : (C ∩ R).Nonempty) : ∃ l, EdgeChain H C L R l := by
  classical
  let U := C.filter fun x => ∃ l, EdgeChain H C L {x} l
  have huC : U ⊆ C := filter_subset _ _
  have hu : U.Nonempty := by
    obtain ⟨x,hx⟩ := hL
    exact ⟨x, mem_filter.mpr ⟨(mem_inter.mp hx).1, [], chain_empty
      (overlap_singleton_right.mpr (mem_inter.mp hx).2)⟩⟩
  have heq : U = C := by
    by_contra hn
    obtain ⟨e,he,heC,⟨x,hx⟩,⟨y,hy⟩⟩ :=
      hC.2 U huC hu (by
        by_contra h
        apply hn
        apply Subset.antisymm huC
        intro z hz
        by_contra hzu
        exact h ⟨z,mem_sdiff.mpr ⟨hz,hzu⟩⟩)
    obtain ⟨l,hl⟩ := (mem_filter.mp (mem_inter.mp hx).2).2
    have hyU : y ∈ U := mem_filter.mpr
      ⟨heC (mem_inter.mp hy).1, l ++ [e],
        chain_extend_to_vertex hl he heC (mem_inter.mp hx).1 (mem_inter.mp hy).1⟩
    exact (mem_sdiff.mp (mem_inter.mp hy).2).2 hyU
  obtain ⟨y,hy⟩ := hR
  have hyU : y ∈ U := heq ▸ (mem_inter.mp hy).1
  obtain ⟨l,hl⟩ := (mem_filter.mp hyU).2
  exact ⟨l,chain_retarget hl (mem_inter.mp hy).2⟩

def ShortestChain (H : Hypergraph V) (C L R : Finset V) (l : List (Finset V)) : Prop :=
  EdgeChain H C L R l ∧ ∀ l', EdgeChain H C L R l' → l.length ≤ l'.length

theorem exists_shortest_chain (hC : Connected H C) (hL : (C ∩ L).Nonempty)
    (hR : (C ∩ R).Nonempty) : ∃ l, ShortestChain H C L R l := by
  classical
  have hex : ∃ n : ℕ, ∃ l, l.length = n ∧ EdgeChain H C L R l := by
    obtain ⟨l,hl⟩ := exists_chain hC hL hR
    exact ⟨l.length,l,rfl,hl⟩
  obtain ⟨l,heq,hl⟩ := Nat.find_spec hex
  refine ⟨l,hl,?_⟩
  intro l' h'
  rw [heq]
  exact Nat.find_min' hex ⟨l',rfl,h'⟩

/-- A shortest chain has no shortcut through any real hyperedge. The
prefix ends with its i-th edge (or L for i = 0), and the suffix begins
with its (j+1)-st edge (or R for j = length). -/
theorem shortest_no_shortcut {l : List (Finset V)} (h : ShortestChain H C L R l)
    {i j : ℕ} (hij : i+1 < j) (hj : j ≤ l.length)
    {f : Finset V} (hf : f ∈ H) (hfC : f ⊆ C)
    (hleft : ∀ a ∈ (L :: l.take i).getLast?, Overlap a f)
    (hright : ∀ b ∈ (l.drop j ++ [R]).head?, Overlap f b) : False := by
  have hc : List.IsChain Overlap ((L :: l) ++ [R]) := h.1.2
  have hp : List.IsChain Overlap (L :: l.take i) := by
    have hh := hc.left_of_append.take (i+1)
    simpa using hh
  have hs : List.IsChain Overlap (l.drop j ++ [R]) := by
    have hh := hc.drop (j+1)
    rw [List.drop_append_of_le_length (by simp; omega)] at hh
    simpa using hh
  let l' := l.take i ++ [f] ++ l.drop j
  have h' : EdgeChain H C L R l' := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [l',List.mem_append,List.mem_singleton] at he
      rcases he with (he | rfl) | he
      · exact h.1.1 e (List.mem_of_mem_take he)
      · exact ⟨hf,hfC⟩
      · exact h.1.1 e (List.mem_of_mem_drop he)
    · have hpf : List.IsChain Overlap ((L :: l.take i) ++ [f]) := by
        apply hp.append (List.isChain_singleton f)
        intro a ha b hb
        have eq : f = b := by simpa using hb
        subst b
        exact hleft a ha
      have hh := hpf.append hs (by
        intro a ha b hb
        have eq : f = a := by
          change a ∈ (((L :: l.take i) ++ [f]).getLast?) at ha
          rw [List.getLast?_concat] at ha
          simpa using ha
        subst a
        exact hright b hb)
      simpa [l',List.append_assoc] using hh
  have hmin := h.2 l' h'
  simp only [l', List.length_append, List.length_take, List.length_drop,
    List.length_singleton] at hmin
  omega

/-- A direct intersection would allow omission of at least one edge. -/
theorem shortest_no_skip {l : List (Finset V)} (h : ShortestChain H C L R l)
    {i j : ℕ} (hij : i < j) (hj : j ≤ l.length)
    (hlink : ∀ a ∈ (L :: l.take i).getLast?,
      ∀ b ∈ (l.drop j ++ [R]).head?, Overlap a b) : False := by
  have hc : List.IsChain Overlap ((L :: l) ++ [R]) := h.1.2
  have hp : List.IsChain Overlap (L :: l.take i) := by
    have hh := hc.left_of_append.take (i+1)
    simpa using hh
  have hs : List.IsChain Overlap (l.drop j ++ [R]) := by
    have hh := hc.drop (j+1)
    rw [List.drop_append_of_le_length (by simp; omega)] at hh
    simpa using hh
  let l' := l.take i ++ l.drop j
  have h' : EdgeChain H C L R l' := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h.1.1 e (List.mem_of_mem_take he)
      · exact h.1.1 e (List.mem_of_mem_drop he)
    · have hh := hp.append hs hlink
      simpa [l',List.append_assoc] using hh
  have hmin := h.2 l' h'
  simp only [l',List.length_append,List.length_take,List.length_drop] at hmin
  omega

def edgeUnion : List (Finset V) → Finset V
  | [] => ∅
  | e :: l => e ∪ edgeUnion l

theorem mem_edgeUnion {l : List (Finset V)} {x : V} :
    x ∈ edgeUnion l ↔ ∃ e ∈ l, x ∈ e := by
  induction l with
  | nil => simp [edgeUnion]
  | cons e l ih =>
    simp only [edgeUnion,mem_union,ih,List.mem_cons] 
    constructor
    · rintro (he | ⟨f,hf,hx⟩)
      · exact ⟨e,Or.inl rfl,he⟩
      · exact ⟨f,Or.inr hf,hx⟩
    · rintro ⟨f,rfl | hf,hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨f,hf,hx⟩

theorem edge_subset_edgeUnion {l : List (Finset V)} {e : Finset V} (he : e ∈ l) :
    e ⊆ edgeUnion l := fun _ hx => mem_edgeUnion.mpr ⟨e,he,hx⟩

theorem edgeUnion_subset {l : List (Finset V)}
    (h : ∀ e ∈ l, e ⊆ C) : edgeUnion l ⊆ C := by
  intro x hx
  obtain ⟨e,he,hxe⟩ := mem_edgeUnion.mp hx
  exact h e he hxe

theorem edgeUnion_connected (hH : Admissible H) {l : List (Finset V)}
    (hne : l ≠ []) (hedges : ∀ e ∈ l, e ∈ H) (hchain : List.IsChain Overlap l) :
    Connected H (edgeUnion l) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have hea := hedges a (by simp)
    have ha : Connected H a := connected_edge hea (card_pos.mp (by have := hH a hea; omega))
    cases l with
    | nil => simpa [edgeUnion] using ha
    | cons b l =>
      have hb : Connected H (edgeUnion (b :: l)) :=
        ih (by simp) (fun e he => hedges e (List.mem_cons_of_mem _ he)) hchain.tail
      have hab : Overlap a b := hchain.rel
      obtain ⟨x,hx⟩ := hab
      apply connected_union_overlap ha hb
      exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,
        edge_subset_edgeUnion (List.mem_cons_self ..) (mem_inter.mp hx).2⟩⟩

end Steiner
