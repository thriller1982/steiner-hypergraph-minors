module
public import Steiner.Chains
public import Steiner.Layering

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C L R : Finset V}
variable {l : List (Finset V)}

/-- Augmented sequence, with the marks as two sentinels. -/
def chainNode (L R : Finset V) (l : List (Finset V)) (i : ℕ) : Finset V :=
  ((L :: l ++ [R])[i]?).getD ∅

theorem node_zero : chainNode L R l 0 = L := by simp [chainNode]

theorem node_final : chainNode L R l (l.length+1) = R := by
  simp [chainNode]

theorem node_internal {i : ℕ} (hi : 0 < i) (hi' : i ≤ l.length) :
    chainNode L R l i = l[i-1]'(by omega) := by
  cases i with
  | zero => omega
  | succ i =>
    simp [chainNode,List.getElem?_append,show i < l.length by omega]

theorem node_left_endpoint {i : ℕ} (hi : i ≤ l.length) :
    (L :: l.take i).getLast? = some (chainNode L R l i) := by
  have htake : (L :: l.take i) = (L :: l).take (i+1) := by simp
  rw [htake, List.getLast?_take]
  simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
  have hlen : i < (L::l).length := by simp; omega
  rw [List.getElem?_eq_getElem hlen]
  simp only [Option.some_or]
  have hfull : i < (L :: l ++ [R]).length := by simp; omega
  simp only [chainNode,List.getElem?_eq_getElem hfull,Option.getD_some]
  congr 1
  exact (List.getElem_append_left hlen).symm

theorem node_right_endpoint {j : ℕ} (hj : j ≤ l.length) :
    (l.drop j ++ [R]).head? = some (chainNode L R l (j+1)) := by
  have h : (L :: l ++ [R]).drop (j+1) = l.drop j ++ [R] := by
    simp [List.drop_append_of_le_length hj]
  rw [← h,List.head?_drop]
  unfold chainNode
  have hlen : j+1 < (L :: l ++ [R]).length := by simp; omega
  rw [List.getElem?_eq_getElem hlen]
  rfl

theorem node_overlap_next (h : EdgeChain H C L R l) {i : ℕ} (hi : i ≤ l.length) :
    Overlap (chainNode L R l i) (chainNode L R l (i+1)) := by
  have hlen : i+1 < (L :: l ++ [R]).length := by simp; omega
  have hc := List.isChain_iff_getElem.mp h.2 i hlen
  have hlen' : i < (L :: l ++ [R]).length := by omega
  unfold chainNode
  rw [List.getElem?_eq_getElem hlen',List.getElem?_eq_getElem hlen]
  exact hc

theorem node_nonadjacent_disjoint (h : ShortestChain H C L R l)
    {i j : ℕ} (hij : i+1 < j) (hj : j ≤ l.length+1) :
    Disjoint (chainNode L R l i) (chainNode L R l j) := by
  by_contra hn
  have hh : Overlap (chainNode L R l i) (chainNode L R l j) :=
    not_disjoint_iff_nonempty_inter.mp hn
  have hi : i ≤ l.length := by omega
  have hj' : j-1 ≤ l.length := by omega
  apply shortest_no_skip h (i := i) (j := j-1) (by omega) hj'
  intro a ha b hb
  rw [node_left_endpoint (L := L) (R := R) hi] at ha
  rw [node_right_endpoint (L := L) (R := R) hj'] at hb
  have ha' : chainNode L R l i = a := by simpa using ha
  have hb' : chainNode L R l (j-1+1) = b := by simpa using hb
  subst a
  subst b
  simpa [show j-1+1=j by omega] using hh

theorem node_edge_span (h : ShortestChain H C L R l)
    {i j : ℕ} (hij : i+2 < j) (hj : j ≤ l.length+1)
    {f : Finset V} (hf : f ∈ H) (hfC : f ⊆ C)
    (hiF : Overlap (chainNode L R l i) f)
    (hjF : Overlap f (chainNode L R l j)) : False := by
  have hi : i ≤ l.length := by omega
  have hj' : j-1 ≤ l.length := by omega
  apply shortest_no_shortcut h (i := i) (j := j-1) (by omega) hj' hf hfC
  · intro a ha
    rw [node_left_endpoint (L := L) (R := R) hi] at ha
    have eq : chainNode L R l i = a := by simpa using ha
    subst a
    exact hiF
  · intro b hb
    rw [node_right_endpoint (L := L) (R := R) hj'] at hb
    have eq : chainNode L R l (j-1+1) = b := by simpa using hb
    subst b
    simpa [show j-1+1=j by omega] using hjF

end Steiner
