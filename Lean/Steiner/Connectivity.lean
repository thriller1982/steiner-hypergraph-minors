module
public import Steiner.Model

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {S A B U E : Finset V}

/-- A hyperedge of the induced subhypergraph crossing a cut. -/
def Crosses (H : Hypergraph V) (S A : Finset V) : Prop :=
  ∃ e ∈ H, e ⊆ S ∧ (e ∩ A).Nonempty ∧ (e ∩ (S \ A)).Nonempty

theorem connected_cut {C : Finset V} (hc : Connected H C) (hCS : C ⊆ S)
    (hcut : ¬ Crosses H S A) :
    C ⊆ A ∨ Disjoint C A := by
  classical
  by_contra hn
  push Not at hn
  have hleft : (C ∩ A).Nonempty := by
    rw [← not_disjoint_iff_nonempty_inter]
    exact hn.2
  have hright : (C \ (C ∩ A)).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    apply hn.1
    intro x hx
    by_contra hxa
    have hm : x ∈ C \ (C ∩ A) := by simp [hx, hxa]
    simp [h] at hm
  obtain ⟨e, he, heC, ⟨x, hx⟩, ⟨y, hy⟩⟩ :=
    hc.2 (C ∩ A) inter_subset_left hleft hright
  apply hcut
  refine ⟨e, he, heC.trans hCS, ⟨x, ?_⟩, ⟨y, ?_⟩⟩
  · simp only [mem_inter] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  · simp only [mem_inter, mem_sdiff] at hy ⊢
    exact ⟨hy.1, hCS hy.2.1, fun hya => hy.2.2 ⟨hy.2.1,hya⟩⟩

theorem connected_union_touch (ha : Connected H A) (hb : Connected H B)
    (ht : Touch H A B) : Connected H (A ∪ B) := by
  classical
  refine ⟨ha.1.mono subset_union_left, ?_⟩
  intro X hx hn hr
  by_contra hcross
  have hcut : ¬ Crosses H (A ∪ B) X := hcross
  have hA := connected_cut ha (S := A ∪ B) (A := X) subset_union_left hcut
  have hB := connected_cut hb (S := A ∪ B) (A := X) subset_union_right hcut
  obtain ⟨e, he, heAB, ⟨a, hea⟩, ⟨b, heb⟩⟩ := ht
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · obtain ⟨x, hx'⟩ := hr
    exact (mem_sdiff.mp hx').2 (union_subset hA hB (mem_sdiff.mp hx').1)
  · apply hcut
    refine ⟨e, he, heAB, ⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp hea).1, hA (mem_inter.mp hea).2⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp heb).1, mem_sdiff.mpr
        ⟨subset_union_right (mem_inter.mp heb).2,
         fun hbx => (disjoint_left.mp hB) (mem_inter.mp heb).2 hbx⟩⟩
  · apply hcut
    refine ⟨e, he, heAB, ⟨b, ?_⟩, ⟨a, ?_⟩⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp heb).1, hB (mem_inter.mp heb).2⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp hea).1, mem_sdiff.mpr
        ⟨subset_union_left (mem_inter.mp hea).2,
         fun hax => (disjoint_left.mp hA) (mem_inter.mp hea).2 hax⟩⟩
  · obtain ⟨x, hx'⟩ := hn
    rcases mem_union.mp (hx hx') with hxa | hxb
    · exact disjoint_left.mp hA hxa hx'
    · exact disjoint_left.mp hB hxb hx'

theorem connected_union_overlap (ha : Connected H A) (hb : Connected H B)
    (hab : (A ∩ B).Nonempty) : Connected H (A ∪ B) := by
  classical
  refine ⟨ha.1.mono subset_union_left, ?_⟩
  intro X hx hn hr
  by_contra hcross
  have hcut : ¬ Crosses H (A ∪ B) X := hcross
  have hA := connected_cut ha (S := A ∪ B) (A := X) subset_union_left hcut
  have hB := connected_cut hb (S := A ∪ B) (A := X) subset_union_right hcut
  obtain ⟨a, ha'⟩ := hab
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · obtain ⟨x, hx'⟩ := hr
    exact (mem_sdiff.mp hx').2 (union_subset hA hB (mem_sdiff.mp hx').1)
  · exact disjoint_left.mp hB (mem_inter.mp ha').2 (hA (mem_inter.mp ha').1)
  · exact disjoint_left.mp hA (mem_inter.mp ha').1 (hB (mem_inter.mp ha').2)
  · obtain ⟨x, hx'⟩ := hn
    rcases mem_union.mp (hx hx') with hxa | hxb
    · exact disjoint_left.mp hA hxa hx'
    · exact disjoint_left.mp hB hxb hx'

/-- A nonempty proper connected region in a larger connected region can
grow by one whole edge that intersects it. -/
theorem grow_connected (hS : Connected H S) (hU : U ⊂ S)
    (hu : U.Nonempty) :
    ∃ e ∈ H, e ⊆ S ∧ (e ∩ U).Nonempty ∧ ¬ e ⊆ U := by
  have hrest : (S \ U).Nonempty := by
    classical
    by_contra h
    apply (not_le_of_gt hU)
    intro x hx
    by_contra hxu
    exact h ⟨x, mem_sdiff.mpr ⟨hx,hxu⟩⟩
  obtain ⟨e, he, heS, hi, ⟨x,hx⟩⟩ :=
    hS.2 U (le_of_lt hU) hu hrest
  exact ⟨e, he, heS, hi, fun hes => (mem_sdiff.mp (mem_inter.mp hx).2).2
    (hes (mem_inter.mp hx).1)⟩

end Steiner
