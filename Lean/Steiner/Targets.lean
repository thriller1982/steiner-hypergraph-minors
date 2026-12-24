module
public import Steiner.Model
public import Mathlib.Data.Fintype.Fin

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A primal fractional coloring, with a nonnegative real coefficient for
each independent subset and total coefficient incident to each vertex ≥ 1.
No optimality or duality is assumed in the definition. -/
def FractionalCover (H : Hypergraph V) (budget : ℝ) : Prop :=
  ∃ a : Finset V → ℝ,
    (∀ S, 0 ≤ a S) ∧ (∀ S, ¬ Independent H S → a S = 0) ∧
    (∀ v, 1 ≤ ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ S), a S) ∧
    (∑ S ∈ (univ : Finset V).powerset, a S) ≤ budget

/-- All three main conclusions, written as actual target propositions.
These definitions are not assertions of proofs. -/
def OrdinaryTarget (H : Hypergraph V) (t : ℕ) : Prop :=
  ∃ f : V → Fin (4*t-2), Proper H f

def WeightedTarget (H : Hypergraph V) (t : ℕ) : Prop :=
  ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
  ∃ S : Fin t → Finset V,
    (∀ i, Independent H (S i)) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    wt w (univ : Finset V) ≤ 3 * ∑ i, wt w (S i)

def PaperTarget : Prop :=
  ∀ (H : Hypergraph V) (t : ℕ), 1 ≤ t → Admissible H →
    ¬ CliqueMinor H (t+1) →
    OrdinaryTarget H t ∧ WeightedTarget H t ∧ FractionalCover H (3*t)

end Steiner
