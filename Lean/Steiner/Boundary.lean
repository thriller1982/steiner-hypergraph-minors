module
public import Steiner.Connectivity

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V}

/-- One color class S in the unprocessed region, forbidden to complete
a hyperedge with its owner's branch B. Edges wholly in B are harmless. -/
def Compatible (H : Hypergraph V) (B S : Finset V) : Prop :=
  ∀ e ∈ H, e ⊆ B ∪ S → Disjoint e S

theorem compatible_empty (H : Hypergraph V) (B : Finset V) :
    Compatible H B ∅ := by
  intro e he hes
  simp

theorem compatible_mono {B B' S S' : Finset V}
    (h : Compatible H B S) (hb : B' ⊆ B) (hs : S' ⊆ S) :
    Compatible H B' S' := by
  intro e he hes
  exact (h e he (hes.trans (union_subset_union hb hs))).mono_right hs

theorem compatible_independent {B S : Finset V}
    (hH : Admissible H) (h : Compatible H B S) : Independent H S := by
  intro e he hes
  have hn : e.Nonempty := card_pos.mp (by have := hH e he; omega)
  obtain ⟨x,hx⟩ := hn
  exact disjoint_left.mp (h e he (hes.trans subset_union_right)) hx (hes hx)

/-- The general gluing step, valid for overlapping branch models because
each color has a separate owner. -/
theorem compatible_glue {B B' X Y : Finset V}
    (hX : Compatible H B X) (hY : Compatible H B' Y)
    (hBX : B ∪ X ⊆ B') :
    Compatible H B (X ∪ Y) := by
  intro e he hes
  have hes' : e ⊆ B' ∪ Y := by
    calc
      e ⊆ B ∪ (X ∪ Y) := hes
      _ = (B ∪ X) ∪ Y := (union_assoc _ _ _).symm
      _ ⊆ B' ∪ Y := union_subset_union hBX Subset.rfl
  have hdy := hY e he hes'
  have hex : e ⊆ B ∪ X := by
    intro x hx
    rcases mem_union.mp (hes hx) with hb | hxy
    · exact mem_union_left _ hb
    · rcases mem_union.mp hxy with hxx | hyy
      · exact mem_union_right _ hxx
      · exact False.elim (disjoint_left.mp hdy hx hyy)
  exact disjoint_union_right.mpr ⟨hX e he hex, hdy⟩

/-- A trace is the nonempty intersection of a whole hyperedge with C,
when that edge lies in B ∪ C and also meets B. -/
def Trace (H : Hypergraph V) (B C Y : Finset V) : Prop :=
  ∃ e ∈ H, e ⊆ B ∪ C ∧ (e ∩ B).Nonempty ∧ Y = e ∩ C ∧ Y.Nonempty

/-- Vertices forbidden individually by a singleton trace. -/
noncomputable def Forbidden (H : Hypergraph V) (B C : Finset V) : Finset V :=
  by classical exact C.filter fun v => Trace H B C {v}

theorem mem_forbidden {B C : Finset V} {x : V} :
    x ∈ Forbidden H B C ↔ x ∈ C ∧ Trace H B C {x} := by
  classical
  simp [Forbidden]

/-- Under singleton trace reduction, an independent class avoiding the
individually forbidden vertices meets no boundary constraint. -/
theorem compatible_of_singleton_traces {B C S : Finset V}
    (hCS : S ⊆ C) (hBC : Disjoint B C) (hi : Independent H S)
    (htrace : ∀ Y, Trace H B C Y → ∃ x ∈ Y, x ∈ Forbidden H B C)
    (hs : Disjoint S (Forbidden H B C)) :
    Compatible H B S := by
  classical
  intro e he hes
  by_contra hn
  rw [not_disjoint_iff_nonempty_inter] at hn
  obtain ⟨x,hx⟩ := hn
  have hxE := (mem_inter.mp hx).1
  have hxS := (mem_inter.mp hx).2
  have heBC : e ⊆ B ∪ C := hes.trans (union_subset_union Subset.rfl hCS)
  have heB : (e ∩ B).Nonempty := by
    by_contra h
    apply hi e he
    intro y hy
    rcases mem_union.mp (hes hy) with hyB | hyS
    · exact False.elim (h ⟨y, mem_inter.mpr ⟨hy, hyB⟩⟩)
    · exact hyS
  have htr : Trace H B C (e ∩ C) :=
    ⟨e,he,heBC,heB,rfl,⟨x, mem_inter.mpr ⟨hxE,hCS hxS⟩⟩⟩
  obtain ⟨y,hy,hf⟩ := htrace (e ∩ C) htr
  have hyS : y ∈ S := by
    rcases mem_union.mp (hes (mem_inter.mp hy).1) with hyB | hyS
    · exact False.elim (disjoint_left.mp hBC hyB (mem_inter.mp hy).2)
    · exact hyS
  exact disjoint_left.mp hs hyS hf

/-- If a trace is inclusion-minimal, no proper subset can complete an
edge with the owner, provided it is itself independent. -/
theorem compatible_of_minimal_trace {B C Y X : Finset V}
    (hBC : Disjoint B C) (hYC : Y ⊆ C) (hXY : X ⊂ Y)
    (hi : Independent H X)
    (hmin : ∀ Z, Trace H B C Z → Z ⊆ Y → Z = Y) :
    Compatible H B X := by
  classical
  intro e he hes
  by_contra hn
  rw [not_disjoint_iff_nonempty_inter] at hn
  obtain ⟨x,hx⟩ := hn
  have hXC : X ⊆ C := (le_of_lt hXY).trans hYC
  have heBC : e ⊆ B ∪ C := hes.trans (union_subset_union Subset.rfl hXC)
  have heB : (e ∩ B).Nonempty := by
    by_contra h
    apply hi e he
    intro y hy
    rcases mem_union.mp (hes hy) with hyB | hyX
    · exact False.elim (h ⟨y,mem_inter.mpr ⟨hy,hyB⟩⟩)
    · exact hyX
  have hz : e ∩ C ⊆ X := by
    intro y hy
    rcases mem_union.mp (hes (mem_inter.mp hy).1) with hyB | hyX
    · exact False.elim (disjoint_left.mp hBC hyB (mem_inter.mp hy).2)
    · exact hyX
  have htr : Trace H B C (e ∩ C) :=
    ⟨e,he,heBC,heB,rfl,⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hXC (mem_inter.mp hx).2⟩⟩⟩
  have heq := hmin (e ∩ C) htr (hz.trans (le_of_lt hXY))
  exact (not_le_of_gt hXY) (heq ▸ hz)

end Steiner
