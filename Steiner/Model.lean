module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Push

@[expose] public section
set_option linter.unusedSectionVars false

/-! The finite hypergraph conventions of the source preprint, section 1.
The vertex type is finite; edges are a finite set of finite vertex sets.
Connectivity is induced connectivity, not connectivity in the ambient
two-section. Touching likewise requires a complete hyperedge in the union.
-/

namespace Steiner
open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

abbrev Hypergraph (V : Type*) := Finset (Finset V)

def Admissible (H : Hypergraph V) : Prop :=
  ∀ e ∈ H, 2 ≤ e.card

def Independent (H : Hypergraph V) (S : Finset V) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ S

def Connected (H : Hypergraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty →
    ∃ e ∈ H, e ⊆ S ∧ (e ∩ A).Nonempty ∧ (e ∩ (S \ A)).Nonempty

def Touch (H : Hypergraph V) (A B : Finset V) : Prop :=
  ∃ e ∈ H, e ⊆ A ∪ B ∧ (e ∩ A).Nonempty ∧ (e ∩ B).Nonempty

/-- Complete minor, in the branch-set sense of Steiner. -/
def CliqueMinor (H : Hypergraph V) (s : ℕ) : Prop :=
  ∃ B : Fin s → Finset V,
    (∀ i, Connected H (B i)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → Touch H (B i) (B j))

def Proper (H : Hypergraph V) {k : ℕ} (f : V → Fin k) : Prop :=
  ∀ i, ∀ e ∈ H, ∃ v ∈ e, f v ≠ i

def wt (w : V → ℝ) (S : Finset V) : ℝ := ∑ x ∈ S, w x

def Sperner (H : Hypergraph V) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, f ⊆ e → f = e

def MinimalEdges (H : Hypergraph V) : Hypergraph V :=
  H.filter fun e => ∀ f ∈ H, f ⊆ e → f = e

theorem independent_mono {H : Hypergraph V} {A B : Finset V}
    (h : Independent H B) (hab : A ⊆ B) : Independent H A := by
  intro e he hes
  exact h e he (hes.trans hab)

theorem touch_symm {H : Hypergraph V} {A B : Finset V}
    (h : Touch H A B) : Touch H B A := by
  obtain ⟨e, he, hs, ha, hb⟩ := h
  exact ⟨e, he, by simpa [union_comm] using hs, hb, ha⟩

theorem touch_mono {H : Hypergraph V} {A B A' B' : Finset V}
    (h : Touch H A B) (ha : A ⊆ A') (hb : B ⊆ B') :
    Touch H A' B' := by
  obtain ⟨e, he, hs, ⟨a, hma⟩, ⟨b, hmb⟩⟩ := h
  refine ⟨e, he, hs.trans (union_subset_union ha hb), ?_, ?_⟩
  · exact ⟨a, mem_inter.mpr ⟨(mem_inter.mp hma).1, ha (mem_inter.mp hma).2⟩⟩
  · exact ⟨b, mem_inter.mpr ⟨(mem_inter.mp hmb).1, hb (mem_inter.mp hmb).2⟩⟩

theorem connected_singleton (H : Hypergraph V) (x : V) :
    Connected H {x} := by
  refine ⟨singleton_nonempty x, ?_⟩
  intro A hA hn hr
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hr
  have hax : a = x := mem_singleton.mp (hA ha)
  have hbx : b = x := mem_singleton.mp (mem_sdiff.mp hb).1
  subst a
  subst b
  exact False.elim ((mem_sdiff.mp hb).2 ha)

theorem connected_edge {H : Hypergraph V} {e : Finset V}
    (he : e ∈ H) (hne : e.Nonempty) : Connected H e := by
  refine ⟨hne, ?_⟩
  intro A ha hn hr
  obtain ⟨a, hma⟩ := hn
  obtain ⟨b, hmb⟩ := hr
  exact ⟨e, he, Subset.rfl, ⟨a, mem_inter.mpr ⟨ha hma, hma⟩⟩,
    ⟨b, mem_inter.mpr ⟨(mem_sdiff.mp hmb).1, hmb⟩⟩⟩

theorem independent_proper_edge {H : Hypergraph V} (h : Sperner H)
    {e A : Finset V} (he : e ∈ H) (ha : A ⊂ e) :
    Independent H A := by
  intro f hf hs
  have eq := h e he f hf (hs.trans (le_of_lt ha))
  subst f
  exact (not_le_of_gt ha) hs

theorem minimalEdges_subset (H : Hypergraph V) : MinimalEdges H ⊆ H :=
  filter_subset _ _

theorem minimalEdges_sperner (H : Hypergraph V) :
    Sperner (MinimalEdges H) := by
  intro e he f hf hfe
  exact (mem_filter.mp he).2 f (minimalEdges_subset H hf) hfe

theorem exists_minimalEdge_below {H : Hypergraph V} {e : Finset V} (he : e ∈ H) :
    ∃ f ∈ MinimalEdges H, f ⊆ e := by
  classical
  induction n : e.card using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases hm : e ∈ MinimalEdges H
    · exact ⟨e, hm, Subset.rfl⟩
    · simp only [MinimalEdges, mem_filter, he, true_and] at hm
      push Not at hm
      obtain ⟨f, hf, hfe, hne⟩ := hm
      have hlt : f.card < e.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hfe, hne⟩)
      obtain ⟨g, hg, hgf⟩ := ih f.card (by omega) hf rfl
      exact ⟨g, hg, hgf.trans hfe⟩

theorem independent_minimalEdges_iff {H : Hypergraph V} {S : Finset V} :
    Independent (MinimalEdges H) S ↔ Independent H S := by
  constructor
  · intro h e he hs
    obtain ⟨f, hf, hfe⟩ := exists_minimalEdge_below he
    exact h f hf (hfe.trans hs)
  · intro h e he
    exact h e (minimalEdges_subset H he)

theorem connected_mono_edges {H K : Hypergraph V} {S : Finset V}
    (hHK : H ⊆ K) (h : Connected H S) : Connected K S := by
  refine ⟨h.1, ?_⟩
  intro A ha hn hr
  obtain ⟨e, he, hs, h1, h2⟩ := h.2 A ha hn hr
  exact ⟨e, hHK he, hs, h1, h2⟩

theorem touch_mono_edges {H K : Hypergraph V} {A B : Finset V}
    (hHK : H ⊆ K) (h : Touch H A B) : Touch K A B := by
  obtain ⟨e, he, hs, h1, h2⟩ := h
  exact ⟨e, hHK he, hs, h1, h2⟩

theorem minor_mono_edges {H K : Hypergraph V} {s : ℕ}
    (hHK : H ⊆ K) (h : CliqueMinor H s) : CliqueMinor K s := by
  obtain ⟨B, hc, hd, ht⟩ := h
  exact ⟨B, fun i => connected_mono_edges hHK (hc i), hd,
    fun i j hij => touch_mono_edges hHK (ht i j hij)⟩

end Steiner
