module
public import Steiner.Recursion
public import Steiner.Marks
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Prod

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C W B : Finset V}

def TwoParts (W : Finset V) (x : V) (k : Fin 2) : Finset V :=
  if k = 0 then {x} else W \ {x}

theorem twoParts_partition (hx : x ∈ W) : Partition W (TwoParts W x) := by
  refine ⟨?_,?_,?_⟩
  · intro j; fin_cases j <;> simp [TwoParts,hx,sdiff_subset]
  · intro y hy
    by_cases h : y = x
    · subst y; exact ⟨0,by simp [TwoParts]⟩
    · exact ⟨1,by simp [TwoParts,hy,h]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [TwoParts] at hij ⊢

theorem twoParts_proper (hx : x ∈ W) (hcard : 2 ≤ W.card) (k : Fin 2) :
    TwoParts W x k ⊂ W := by
  have hsub := (twoParts_partition hx).1 k
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsub,?_⟩
  fin_cases k
  · intro heq
    have hc := congrArg Finset.card heq
    simp [TwoParts] at hc
    omega
  · intro heq
    have h : x ∈ TwoParts W x ((fun i => i) ⟨1,by decide⟩) := by
      rw [heq]; exact hx
    simp [TwoParts] at h

theorem independent_singleton (hH : Admissible H) (x : V) : Independent H {x} := by
  intro e he hes
  have hh := card_le_card hes
  have hp := hH e he
  simp at hh
  omega

theorem twoParts_independent_small (hH : Admissible H) (hS : Sperner H)
    (hx : x ∈ W) (hsmall : W.card = 1 ∨ W ∈ H) (k : Fin 2) :
    Independent H (TwoParts W x k) := by
  rcases hsmall with hone | he
  · have eq : W = {x} := by
      obtain ⟨y,hy⟩ := card_eq_one.mp hone
      have hxy : x = y := by simpa [hy] using hx
      simp [hy,hxy]
    exact independent_mono (independent_singleton hH x)
      (by rw [← eq]; exact (twoParts_partition hx).1 k)
  · exact independent_proper_edge hS he (twoParts_proper hx (hH W he) k)

/-- An independent class outside an empty owner. -/
theorem compatible_emptyOwner {S : Finset V} (hi : Independent H S) :
    Compatible H ∅ S := by
  intro e he hs
  exact False.elim (hi e he (by simpa using hs))

theorem touch_of_forbidden_member (hx : x ∈ Forbidden H B C) (hxW : x ∈ W) :
    Touch H B W := by
  obtain ⟨_,e,he,hes,hm,hetrace,_⟩ := mem_forbidden.mp hx
  have hxe : x ∈ e := (mem_inter.mp (show x ∈ e ∩ C by rw [← hetrace]; simp)).1
  refine ⟨e,he,?_,hm,⟨x,mem_inter.mpr ⟨hxe,hxW⟩⟩⟩
  intro y hy
  rcases mem_union.mp (hes hy) with hyB | hyC
  · exact mem_union_left _ hyB
  · have hys : y ∈ ({x} : Finset V) := hetrace ▸ mem_inter.mpr ⟨hy,hyC⟩
    exact mem_union_right _ (by simpa [mem_singleton.mp hys] using hxW)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Type*} [DecidableEq G]

noncomputable def MarksOf (H : Hypergraph V) (C : Finset V)
    (B : ι → Finset V) (g : ι → G) (a : G) : Finset (Finset V) :=
  (GroupActive B g a).image fun i => Forbidden H (B i) C

theorem mem_marksOf {B : ι → Finset V} {g : ι → G} {a : G} {L : Finset V} :
    L ∈ MarksOf H C B g a ↔ ∃ i, (B i).Nonempty ∧ g i = a ∧
      Forbidden H (B i) C = L := by
  classical
  simp [MarksOf,mem_groupActive,and_assoc]

theorem marksOf_family {B : ι → Finset V} {g : ι → G}
    (hm : Marked H C B) (a : G) : MarkFamily C (MarksOf H C B g a) := by
  intro L hL
  obtain ⟨i,hi,_,rfl⟩ := mem_marksOf.mp hL
  exact ⟨hm i hi,fun x hx => (mem_forbidden.mp hx).1⟩

/-- A mark hit by W supplies every required contact for a new branch. -/
theorem marks_hit_touches {B : ι → Finset V} {g : ι → G} {a : G}
    (h : Hits W (MarksOf H C B g a))
    (i : ι) (hi : (B i).Nonempty) (hg : g i = a) : Touch H (B i) W := by
  obtain ⟨x,hx⟩ := h _ (mem_marksOf.mpr ⟨i,hi,hg,rfl⟩)
  exact touch_of_forbidden_member (mem_inter.mp hx).2 (mem_inter.mp hx).1

theorem small_connected (hx : W.Nonempty) (hsmall : W.card = 1 ∨ W ∈ H) :
    Connected H W := by
  rcases hsmall with hone | he
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hone
    exact connected_singleton H x
  · exact connected_edge he hx

theorem small_nonempty (hH : Admissible H) (hsmall : W.card = 1 ∨ W ∈ H) :
    W.Nonempty := by
  apply card_pos.mp
  rcases hsmall with h | he
  · omega
  · have := hH W he; omega

end Steiner
