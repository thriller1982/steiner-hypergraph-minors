module
public import Steiner.Fractional

@[expose] public section
namespace Steiner
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Ordinary weak hypergraph coloring: no hyperedge is monochromatic. -/
theorem chromatic_main (H : Hypergraph V) (t : ℕ) (ht : 1 ≤ t)
    (hedges : ∀ e ∈ H, 2 ≤ e.card)
    (hminor : ¬ CliqueMinor H (t+1)) :
    ∃ f : V → Fin (4*t-2), ∀ i e, e ∈ H → ∃ v ∈ e, f v ≠ i :=
  ordinary_bound hedges ht hminor

/-- t pairwise disjoint independent sets covering at least a third
of any nonnegative real vertex weight. Empty classes are permitted. -/
theorem weighted_main (H : Hypergraph V) (t : ℕ) (ht : 1 ≤ t)
    (hedges : ∀ e ∈ H, 2 ≤ e.card)
    (hminor : ¬ CliqueMinor H (t+1))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ S : Fin t → Finset V,
      (∀ i, ∀ e ∈ H, ¬ e ⊆ S i) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      (∑ v, w v) ≤ 3 * ∑ i, ∑ v ∈ S i, w v :=
  weighted_bound hedges ht hminor w hw

/-- Primal fractional coloring: coefficients are nonnegative, vanish
on non-independent subsets, cover every vertex to weight one or more,
and have total weight at most 3t. -/
theorem fractional_main (H : Hypergraph V) (t : ℕ) (ht : 1 ≤ t)
    (hedges : ∀ e ∈ H, 2 ≤ e.card)
    (hminor : ¬ CliqueMinor H (t+1)) :
    ∃ a : Finset V → ℝ,
      (∀ S, 0 ≤ a S) ∧ (∀ S, (∃ e ∈ H, e ⊆ S) → a S = 0) ∧
      (∀ v, 1 ≤ ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ S), a S) ∧
      (∑ S ∈ (univ : Finset V).powerset, a S) ≤ 3*t := by
  obtain ⟨a,ha,hs,hcover,hbudget⟩ := fractional_bound hedges ht hminor
  exact ⟨a,ha,fun S ⟨e,he,hsub⟩ => hs S (fun hi => hi e he hsub),hcover,hbudget⟩

end Steiner
