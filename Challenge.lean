module
public import Steiner.Model
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Steiner.Palomar
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-! Comparator challenge only. These three holes specify the target;
this module is not a proof and is not imported by the solution. -/

theorem chromatic_main (H : Hypergraph V) (t : ℕ) (ht : 1 ≤ t)
    (hedges : ∀ e ∈ H, 2 ≤ e.card)
    (hminor : ¬ CliqueMinor H (t+1)) :
    ∃ f : V → Fin (4*t-2), ∀ i e, e ∈ H → ∃ v ∈ e, f v ≠ i := by sorry

theorem weighted_main (H : Hypergraph V) (t : ℕ) (ht : 1 ≤ t)
    (hedges : ∀ e ∈ H, 2 ≤ e.card)
    (hminor : ¬ CliqueMinor H (t+1))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ S : Fin t → Finset V,
      (∀ i, ∀ e ∈ H, ¬ e ⊆ S i) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      (∑ v, w v) ≤ 3 * ∑ i, ∑ v ∈ S i, w v := by sorry

theorem fractional_main (H : Hypergraph V) (t : ℕ) (ht : 1 ≤ t)
    (hedges : ∀ e ∈ H, 2 ≤ e.card)
    (hminor : ¬ CliqueMinor H (t+1)) :
    ∃ a : Finset V → ℝ,
      (∀ S, 0 ≤ a S) ∧ (∀ S, (∃ e ∈ H, e ⊆ S) → a S = 0) ∧
      (∀ v, 1 ≤ ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ S), a S) ∧
      (∑ S ∈ (univ : Finset V).powerset, a S) ≤ 3*t := by sorry

end Steiner.Palomar
