module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Steiner
open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- A finite family of finite vertex sets, each representing one hyperedge. -/
abbrev Hypergraph (V : Type*) := Finset (Finset V)

/-- A nonempty vertex set whose every nontrivial cut is crossed by an edge contained in the set. -/
def Connected (H : Hypergraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty →
    ∃ e ∈ H, e ⊆ S ∧ (e ∩ A).Nonempty ∧ (e ∩ (S \ A)).Nonempty

/-- Two vertex sets touch if a hyperedge contained in their union meets both. -/
def Touch (H : Hypergraph V) (A B : Finset V) : Prop :=
  ∃ e ∈ H, e ⊆ A ∪ B ∧ (e ∩ A).Nonempty ∧ (e ∩ B).Nonempty

/-- A complete minor of order s consists of s disjoint connected branch sets touching pairwise. -/
def CliqueMinor (H : Hypergraph V) (s : ℕ) : Prop :=
  ∃ B : Fin s → Finset V,
    (∀ i, Connected H (B i)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → Touch H (B i) (B j))

end Steiner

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
