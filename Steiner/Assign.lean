module
public import Steiner.Traces
public import Steiner.Layering
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {W : Finset V}
variable {J K : Type*} [Fintype K] [DecidableEq K]

/-- Insert a small colored partition into distinct palette slots, leaving
all unused classes empty. -/
noncomputable def Assign (e : J ↪ K) (S : J → Finset V) (c : K) : Finset V :=
  by classical exact if h : ∃ j, e j = c then S (Classical.choose h) else ∅

theorem assign_at (e : J ↪ K) (S : J → Finset V) (j : J) :
    Assign e S (e j) = S j := by
  classical
  unfold Assign
  have hex : ∃ a, e a = e j := ⟨j,rfl⟩
  rw [dite_eq_left hex]
  exact congrArg S (e.injective (Classical.choose_spec hex))

theorem assign_cases (e : J ↪ K) (S : J → Finset V) (c : K) :
    Assign e S c = ∅ ∨ ∃ j, e j = c ∧ Assign e S c = S j := by
  classical
  by_cases h : ∃ j, e j = c
  · obtain ⟨j,rfl⟩ := h
    exact Or.inr ⟨j,rfl,assign_at e S j⟩
  · exact Or.inl (by simp [Assign,h])

theorem packing_assign {B : K → Finset V} (e : J ↪ K) (S : J → Finset V)
    (hsub : ∀ j, S j ⊆ W)
    (hcompat : ∀ j, Compatible H (B (e j)) (S j))
    (hdis : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    Packing H W B (Assign e S) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro c
    rcases assign_cases e S c with h | ⟨j,hj,h⟩
    · simp [h]
    · rw [h]; exact hsub j
  · intro c
    rcases assign_cases e S c with h | ⟨j,hj,h⟩
    · rw [h]; exact compatible_empty H (B c)
    · rw [h,← hj]; exact hcompat j
  · intro c d hcd
    rcases assign_cases e S c with h | ⟨i,hi,h⟩
    · simp [h]
    · rcases assign_cases e S d with h' | ⟨j,hj,h'⟩
      · simp [h']
      · rw [h,h']
        apply hdis
        intro heq
        exact hcd (hi.symm.trans ((congrArg e heq).trans hj))

theorem cover_assign (e : J ↪ K) (S : J → Finset V)
    (h : Cover W S) : Cover W (Assign e S) := by
  intro x hx
  obtain ⟨j,hj⟩ := h x hx
  exact ⟨e j, by simpa [assign_at] using hj⟩

theorem assign_owner_inclusion {B B' : K → Finset V} (e : J ↪ K) (S : J → Finset V)
    (hB : ∀ c, B c ⊆ B' c) (hS : ∀ j, S j ⊆ B' (e j)) :
    ∀ c, B c ∪ Assign e S c ⊆ B' c := by
  intro c
  apply union_subset (hB c)
  rcases assign_cases e S c with h | ⟨j,hj,h⟩
  · simp [h]
  · rw [h,← hj]; exact hS j

theorem wt_nonneg (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (S : Finset V) :
    0 ≤ wt w S := sum_nonneg fun x _ => hw x

theorem wt_assign_ge (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (e : J ↪ K) (S : J → Finset V) (j : J) :
    wt w (S j) ≤ ∑ c, wt w (Assign e S c) := by
  classical
  rw [← assign_at e S j]
  exact single_le_sum (fun c _ => wt_nonneg w hw _) (mem_univ (e j))

end Steiner
