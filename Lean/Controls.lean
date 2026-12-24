import Steiner.Directed

namespace Steiner.Controls
open Finset
open scoped BigOperators

def K (n : ℕ) : Hypergraph (Fin n) := (univ : Finset (Fin n)).powersetCard 2

theorem k_admissible (n : ℕ) : Admissible (K n) := by
  intro e he
  exact le_of_eq (Finset.mem_powersetCard.mp he).2.symm

theorem k_complete_minor (n : ℕ) : CliqueMinor (K n) n := by
  classical
  refine ⟨fun i => {i},fun i => connected_singleton _ i,?_,?_⟩
  · intro i j hij
    simpa using hij
  · intro i j hij
    refine ⟨{i,j},?_,?_,?_,?_⟩
    · apply mem_powersetCard.mpr
      exact ⟨subset_univ _,by simp [hij]⟩
    · simp
    · exact ⟨i,by simp⟩
    · exact ⟨j,by simp⟩

theorem minor_card_le {V : Type*} [DecidableEq V] [Fintype V] {H : Hypergraph V} {s : ℕ}
    (h : CliqueMinor H s) : s ≤ Fintype.card V := by
  classical
  obtain ⟨B,hc,hd,_⟩ := h
  let f : Fin s → V := fun i => Classical.choose (hc i).1
  have hf : ∀ i, f i ∈ B i := fun i => Classical.choose_spec (hc i).1
  have hi : Function.Injective f := by
    intro i j heq
    by_contra hn
    exact disjoint_left.mp (hd i j hn) (hf i) (heq.symm ▸ hf j)
  simpa using Fintype.card_le_of_injective f hi

/-- Positive: an actual complete graph has a clique model, but cannot
have more branch sets than vertices. Apply all three universal bounds. -/
example : ¬ CliqueMinor (K 2) 3 := by
  intro h; have := minor_card_le h; simp at this
example : OrdinaryTarget (K 2) 2 :=
  ordinary_bound (k_admissible 2) (by decide) (by
    intro h; have := minor_card_le h; simp at this)
example : WeightedTarget (K 2) 2 :=
  weighted_bound (k_admissible 2) (by decide) (by
    intro h; have := minor_card_le h; simp at this)
example : FractionalCover (K 2) 6 := by
  convert fractional_bound (t := 2) (k_admissible 2) (by decide) (by
    intro h; have := minor_card_le h; simp at this) using 1
  norm_num

/-- Negative: the whole hyperedge must lie inside the union, even if its
two selected vertices have a common ambient hyperedge. -/
def Triple : Hypergraph (Fin 3) := {univ}
example : ¬ Touch Triple ({0} : Finset (Fin 3)) {1} := by
  rintro ⟨e,he,hsub,_,_⟩
  have heq : e = univ := by simpa [Triple] using he
  subst e
  have hh := hsub (show (2 : Fin 3) ∈ (univ : Finset (Fin 3)) by simp)
  have := show (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) ∪ {1} by decide
  exact this hh
example : ¬ Connected Triple ({0,1} : Finset (Fin 3)) := by
  intro h
  obtain ⟨e,he,hes,_,_⟩ := h.2 {0} (by decide) (by simp) (by decide)
  have heq : e = univ := by simpa [Triple] using he
  subst e
  have hh := hes (show (2 : Fin 3) ∈ (univ : Finset (Fin 3)) by simp)
  exact (by decide : (2 : Fin 3) ∉ ({0,1} : Finset (Fin 3))) hh

/-- Negative: dropping clique exclusion gives K3, not 2-colorable. -/
example : ¬ OrdinaryTarget (K 3) 1 := by
  rintro ⟨f,hf⟩
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    have he : ({i,j} : Finset (Fin 3)) ∈ K 3 :=
      mem_powersetCard.mpr ⟨subset_univ _,by simp [hne]⟩
    obtain ⟨v,hv,hfv⟩ := hf (f i) _ he
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hfv rfl
    · exact hfv heq.symm
  have hh := Fintype.card_le_of_injective f hinj
  simp at hh

theorem k_independent_card {n : ℕ} {S : Finset (Fin n)} (h : Independent (K n) S) :
    S.card ≤ 1 := by
  by_contra hn
  obtain ⟨e,he,hcard⟩ := exists_subset_card_eq (s := S) (n := 2) (by omega)
  exact h e (mem_powersetCard.mpr ⟨subset_univ _,hcard⟩) he

/-- Negative: unit weights on K4 cannot be covered to a third by one
independent set. -/
example : ¬ WeightedTarget (K 4) 1 := by
  intro h
  obtain ⟨S,hi,_,hwt⟩ := h (fun _ => 1) (by simp)
  have hc := k_independent_card (hi 0)
  simp [wt] at hwt
  have hc' : ((S 0).card : ℝ) ≤ 1 := by exact_mod_cast hc
  linarith

/-- Negative: K4 cannot have a fractional coloring of total weight 3. -/
example : ¬ FractionalCover (K 4) 3 := by
  classical
  rintro ⟨a,ha,hzero,hcover,hbudget⟩
  let P := (univ : Finset (Fin 4)).powerset
  have hc : (4 : ℝ) ≤ ∑ v : Fin 4, ∑ S ∈ P.filter (fun S => v ∈ S), a S := by
    calc
      (4 : ℝ) = ∑ _v : Fin 4, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun v _ => hcover v
  have hs : (∑ v : Fin 4, ∑ S ∈ P.filter (fun S => v ∈ S), a S) =
      ∑ S ∈ P, (S.card : ℝ) * a S := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    rw [← sum_filter]
    have heq : (univ : Finset (Fin 4)).filter (fun v => v ∈ S) = S := by ext x; simp
    rw [heq]
    simp
  rw [hs] at hc
  have hsum : (∑ S ∈ P, (S.card : ℝ) * a S) ≤ ∑ S ∈ P, a S := by
    apply sum_le_sum
    intro S _
    by_cases hi : Independent (K 4) S
    · have hcard : (S.card : ℝ) ≤ 1 := by exact_mod_cast k_independent_card hi
      nlinarith [ha S]
    · rw [hzero S hi]
      simp
  change (∑ S ∈ P, a S) ≤ 3 at hbudget
  linarith

def D2 : Digraph (Fin 2) := fun x y => x ≠ y
example : ¬ Acyclic D2 (univ : Finset (Fin 2)) := by
  intro h
  apply h 0 (mem_univ 0)
  exact Relation.TransGen.tail (Relation.TransGen.single
    (show InducedArc D2 univ 0 1 by simp [InducedArc,D2]))
    (show InducedArc D2 univ 1 0 by simp [InducedArc,D2])
example : Acyclic D2 ({0} : Finset (Fin 2)) :=
  (independent_iff_acyclic (fun _ h => h rfl)).mp
    (independent_singleton (strongHypergraph_admissible D2) 0)

end Steiner.Controls
