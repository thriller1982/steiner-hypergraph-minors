module
public import Steiner.Capacity

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C B Y : Finset V}

theorem trace_subset (h : Trace H B C Y) : Y ⊆ C := by
  obtain ⟨e,he,hes,hm,rfl,hn⟩ := h
  exact inter_subset_right

theorem trace_nonempty (h : Trace H B C Y) : Y.Nonempty := by
  obtain ⟨e,he,hes,hm,rfl,hn⟩ := h
  exact hn

theorem trace_owner_nonempty (h : Trace H B C Y) : B.Nonempty := by
  obtain ⟨e,he,hes,⟨x,hx⟩,rfl,hn⟩ := h
  exact ⟨x,(mem_inter.mp hx).2⟩

theorem trace_touch (h : Trace H B C Y) : Touch H B C := by
  obtain ⟨e,he,hes,hm,rfl,hn⟩ := h
  exact ⟨e,he,hes,hm,hn⟩

theorem trace_independent (hS : Sperner H) (hBC : Disjoint B C) (h : Trace H B C Y) :
    Independent H Y := by
  obtain ⟨e,he,hes,⟨x,hx⟩,rfl,hn⟩ := h
  apply independent_proper_edge hS he
  refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
  intro heq
  have hxC := (mem_inter.mp (show x ∈ e ∩ C by rw [heq]; exact (mem_inter.mp hx).1)).2
  exact disjoint_left.mp hBC (mem_inter.mp hx).2 hxC

theorem trace_absorb_connected (hB : Connected H B) (h : Trace H B C Y) :
    Connected H (B ∪ Y) := by
  obtain ⟨e,he,hes,hm,rfl,hn⟩ := h
  have heNon : e.Nonempty := by obtain ⟨x,hx⟩ := hm; exact ⟨x,(mem_inter.mp hx).1⟩
  have heq : B ∪ (e ∩ C) = B ∪ e := by
    ext x; simp only [mem_union,mem_inter]
    constructor
    · rintro (hb | ⟨he,_⟩)
      · exact Or.inl hb
      · exact Or.inr he
    · rintro (hb | he)
      · exact Or.inl hb
      · rcases mem_union.mp (hes he) with hB | hC
        · exact Or.inl hB
        · exact Or.inr ⟨he,hC⟩
  rw [heq]
  exact connected_union_overlap hB (connected_edge he heNon) (by simpa [inter_comm] using hm)

def MinimalTrace (H : Hypergraph V) (B C Y : Finset V) : Prop :=
  Trace H B C Y ∧ ∀ Z, Trace H B C Z → Z ⊆ Y → Z = Y

theorem exists_minimal_trace_below (h : Trace H B C Y) :
    ∃ Z ⊆ Y, MinimalTrace H B C Z := by
  classical
  induction n : Y.card using Nat.strong_induction_on generalizing Y with
  | ind n ih =>
    by_cases hm : MinimalTrace H B C Y
    · exact ⟨Y,Subset.rfl,hm⟩
    · have hnot : ¬ ∀ Z, Trace H B C Z → Z ⊆ Y → Z = Y :=
        fun hp => hm ⟨h,hp⟩
      push Not at hnot
      obtain ⟨Z,hZ,hZY,hne⟩ := hnot
      have hlt : Z.card < Y.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZY,hne⟩)
      obtain ⟨Q,hQ,hmin⟩ := ih Z.card (by omega) hZ rfl
      exact ⟨Q,hQ.trans hZY,hmin⟩

theorem trace_reduction (H : Hypergraph V) (B C : Finset V) :
    (∀ Y, Trace H B C Y → ∃ x ∈ Y, x ∈ Forbidden H B C) ∨
    (∃ Y, MinimalTrace H B C Y ∧ 2 ≤ Y.card) := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨⟨Y,hY,hbad⟩,hno⟩ := hn
  obtain ⟨Z,hZY,hmin⟩ := exists_minimal_trace_below hY
  have hcard : Z.card < 2 := hno Z hmin
  have hpos : 0 < Z.card := card_pos.mpr (trace_nonempty hmin.1)
  have hone : Z.card = 1 := by omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp hone
  have hxC := trace_subset hmin.1 (mem_singleton_self x)
  exact hbad x (hZY (mem_singleton_self x)) (mem_forbidden.mpr ⟨hxC,hmin.1⟩)

end Steiner
