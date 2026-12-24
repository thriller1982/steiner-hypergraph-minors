module
public import Steiner.Model

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V}

/-- A finite family of classes that partitions W, including empty classes. -/
def Partition {ι : Type*} (W : Finset V) (I : ι → Finset V) : Prop :=
  (∀ i, I i ⊆ W) ∧ (∀ x ∈ W, ∃ i, x ∈ I i) ∧
  (∀ i j, i ≠ j → Disjoint (I i) (I j))

/-- The second case of the joining lemma in the preprint. -/
def JoinWitness (H : Hypergraph V) (C L R : Finset V) : Prop :=
  ∃ W ⊆ C, Connected H W ∧ (W ∩ L).Nonempty ∧ (W ∩ R).Nonempty ∧
    ∃ I : Fin 3 → Finset V,
      Partition W I ∧ (∀ i, Independent H (I i)) ∧
      W ∩ L ⊆ I 0 ∧ Disjoint (W ∩ R) (I 0)

/-- The modulo-three step of the shortest-chain argument.
If each layer is independent, an edge meets layers whose labels differ
by at most two, and the two marks have the required residues, then the
three residue classes are a valid joining partition. -/
theorem join_of_layers {C L R W : Finset V}
    (hH : Admissible H) (hWC : W ⊆ C) (hW : Connected H W)
    (hL : (W ∩ L).Nonempty) (hR : (W ∩ R).Nonempty)
    (d : V → ℕ)
    (hind : ∀ n : ℕ, Independent H (W.filter fun x => d x = n))
    (hspan : ∀ e ∈ H, e ⊆ W → ∀ x ∈ e, ∀ y ∈ e, d x ≤ d y + 2)
    (hl : ∀ x ∈ W ∩ L, d x % 3 = 0)
    (hr : ∀ x ∈ W ∩ R, d x % 3 ≠ 0) :
    JoinWitness H C L R := by
  classical
  let I : Fin 3 → Finset V := fun i => W.filter fun x => d x % 3 = i.val
  refine ⟨W, hWC, hW, hL, hR, I, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => filter_subset _ _, ?_, ?_⟩
    · intro x hx
      exact ⟨⟨d x % 3, Nat.mod_lt _ (by decide)⟩, mem_filter.mpr ⟨hx,rfl⟩⟩
    · intro i j hij
      rw [disjoint_left]
      intro x hxi hxj
      apply hij
      apply Fin.ext
      exact (mem_filter.mp hxi).2.symm.trans (mem_filter.mp hxj).2
  · intro i e he hes
    have heW : e ⊆ W := hes.trans (filter_subset _ _)
    have hne : e.Nonempty := card_pos.mp (by have := hH e he; omega)
    obtain ⟨x,hx⟩ := hne
    apply hind (d x) e he
    intro y hy
    refine mem_filter.mpr ⟨heW hy, ?_⟩
    have h1 := hspan e he heW x hx y hy
    have h2 := hspan e he heW y hy x hx
    have hm : d x % 3 = d y % 3 :=
      (mem_filter.mp (hes hx)).2.trans (mem_filter.mp (hes hy)).2.symm
    omega
  · intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).1, hl x hx⟩
  · rw [disjoint_left]
    intro x hxr hxi
    exact hr x hxr (mem_filter.mp hxi).2

end Steiner
