module
public import Steiner.ChainGeometry

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C L R : Finset V}
variable {l : List (Finset V)}

def firstLayer (L : Finset V) (l : List (Finset V)) (x : V) : ℕ :=
  (L :: l).findIdx fun e => decide (x ∈ e)

theorem node_prefix_eq {i : ℕ} (hi : i ≤ l.length) :
    chainNode L R l i = (L :: l)[i]'(by simp; omega) := by
  cases i with
  | zero => simp [node_zero]
  | succ i =>
    have hpos : 0 < i + 1 := by omega
    rw [node_internal hpos hi]
    simp

theorem firstLayer_bound {x : V} (hx : x ∈ edgeUnion l) :
    firstLayer L l x ≤ l.length := by
  obtain ⟨e,he,hxe⟩ := mem_edgeUnion.mp hx
  have hh : ∃ e ∈ (L :: l), (decide (x ∈ e)) = true :=
    ⟨e,List.mem_cons_of_mem _ he,by simp [hxe]⟩
  have hlt := List.findIdx_lt_length_of_exists hh
  simp only [firstLayer,List.length_cons] at *
  omega

theorem firstLayer_mem {x : V} (hx : x ∈ edgeUnion l) :
    x ∈ chainNode L R l (firstLayer L l x) := by
  have hb := firstLayer_bound (L := L) hx
  rw [node_prefix_eq hb]
  have hlt : firstLayer L l x < (L::l).length := by simp; omega
  have h := List.findIdx_getElem (p := fun e => decide (x ∈ e))
    (xs := L :: l) (w := hlt)
  exact of_decide_eq_true h

theorem firstLayer_le_of_mem {x : V} {i : ℕ} (hi : i ≤ l.length)
    (hx : x ∈ chainNode L R l i) : firstLayer L l x ≤ i := by
  by_contra hn
  have hlt : i < firstLayer L l x := by omega
  have hnot := List.not_of_lt_findIdx (p := fun e => decide (x ∈ e))
    (xs := L :: l) (i := i) hlt
  rw [node_prefix_eq hi] at hx
  simp [hx] at hnot

theorem firstLayer_zero {x : V} (hx : x ∈ L) :
    firstLayer L l x = 0 := by
  simp [firstLayer,List.findIdx_cons,hx]

theorem firstLayer_zero_mem {x : V} (hx : x ∈ edgeUnion l)
    (h0 : firstLayer L l x = 0) : x ∈ L := by
  have hm := firstLayer_mem (L := L) (R := L) hx
  simpa [h0,node_zero] using hm

theorem firstLayer_end (h : ShortestChain H C L R l)
    {x : V} (hx : x ∈ edgeUnion l) (hxR : x ∈ R) :
    firstLayer L l x = l.length := by
  have hle := firstLayer_bound (L := L) hx
  by_contra hn
  have hdis := node_nonadjacent_disjoint h
    (i := firstLayer L l x) (j := l.length+1) (by omega) (by omega)
  exact disjoint_left.mp hdis (firstLayer_mem hx) (by simpa [node_final] using hxR)

def finalLayer (L R : Finset V) (l : List (Finset V)) (x : V) : ℕ :=
  if x ∈ R ∧ l.length % 3 = 0 then l.length+1 else firstLayer L l x

theorem finalLayer_bound {x : V} (hx : x ∈ edgeUnion l) :
    finalLayer L R l x ≤ l.length+1 := by
  have := firstLayer_bound (L := L) hx
  unfold finalLayer
  split <;> omega

theorem finalLayer_mem {x : V} (hx : x ∈ edgeUnion l) :
    x ∈ chainNode L R l (finalLayer L R l x) := by
  unfold finalLayer
  split
  · rename_i h
    simpa [node_final] using h.1
  · exact firstLayer_mem hx

theorem finalLayer_eq_first_of_lt (h : ShortestChain H C L R l)
    {x : V} (hx : x ∈ edgeUnion l) (hsmall : firstLayer L l x < l.length) :
    finalLayer L R l x = firstLayer L l x := by
  unfold finalLayer
  split
  · rename_i h'
    have := firstLayer_end h hx h'.1
    omega
  · rfl

theorem node_internal_edge (h : EdgeChain H C L R l)
    {i : ℕ} (hi : 0 < i) (hi' : i ≤ l.length) :
    chainNode L R l i ∈ H :=
  (h.1 (chainNode L R l i) (by rw [node_internal hi hi']; exact List.getElem_mem _)).1

theorem node_internal_subset (_h : EdgeChain H C L R l)
    {i : ℕ} (hi : 0 < i) (hi' : i ≤ l.length) :
    chainNode L R l i ⊆ edgeUnion l :=
  edge_subset_edgeUnion (by rw [node_internal hi hi']; exact List.getElem_mem _)

theorem finalLayer_left_subset (h : ShortestChain H C L R l)
    {x : V} (hx : x ∈ edgeUnion l) (h0 : finalLayer L R l x = 0) :
    x ∈ chainNode L R l 1 := by
  have hL : x ∈ L := by
    have := finalLayer_mem (L := L) (R := R) hx
    simpa [h0,node_zero] using this
  obtain ⟨e,he,hxe⟩ := mem_edgeUnion.mp hx
  obtain ⟨i,hi,heq⟩ := List.getElem_of_mem he
  have hn : x ∈ chainNode L R l (i+1) := by
    rw [node_internal (by omega) (by omega)]
    simpa [heq] using hxe
  by_cases hi0 : i = 0
  · simpa [hi0] using hn
  · have hd := node_nonadjacent_disjoint h (i := 0) (j := i+1) (by omega) (by omega)
    exact False.elim (disjoint_left.mp hd (by simpa [node_zero] using hL) hn)

/-- A positive layer lies in a genuine edge. The possible extra layer
at the right sentinel is instead contained in the last genuine edge. -/
theorem finalLayer_positive_subset (h : ShortestChain H C L R l)
    {x : V} (hx : x ∈ edgeUnion l) {i : ℕ} (_hi : 0 < i)
    (hxi : finalLayer L R l x = i) :
    x ∈ chainNode L R l (min i l.length) := by
  have hbound := finalLayer_bound (L := L) (R := R) hx
  by_cases hil : i ≤ l.length
  · rw [min_eq_left hil,← hxi]
    exact finalLayer_mem hx
  · have hlast : i = l.length+1 := by omega
    rw [hlast, min_eq_right (by omega)]
    have hxR : x ∈ R := by
      have hh := finalLayer_mem (L := L) (R := R) hx
      simpa [hxi,hlast,node_final] using hh
    have hh := firstLayer_mem (L := L) (R := R) hx
    rwa [firstLayer_end h hx hxR] at hh

end Steiner
