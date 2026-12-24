module
public import Steiner.Weighted
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {H : Hypergraph V}

/-- One heavy independent set is a consequence of the stronger t-class
weighted selection theorem. -/
theorem heavy_independent {t : ℕ} (ht : 1 ≤ t) (h : WeightedTarget H t)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ S : Finset V, Independent H S ∧ wt w (univ : Finset V) ≤ (3*(t:ℝ)) * wt w S := by
  classical
  obtain ⟨I,hi,_,hwt⟩ := h w hw
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin t)) (fun k => wt w (I k))
    ⟨⟨0,by omega⟩,mem_univ _⟩
  have hsum : (∑ k, wt w (I k)) ≤ (t:ℝ) * wt w (I j) := by
    calc
      _ ≤ ∑ _k : Fin t, wt w (I j) := sum_le_sum hj
      _ = _ := by simp
  exact ⟨I j,hi j,by linarith⟩

def Incidence (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else 0

theorem incidence_injective : Function.Injective (Incidence : Finset V → V → ℝ) := by
  intro S T heq
  ext x
  have h := congrFun heq x
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [Incidence,hs,ht] at h ⊢

noncomputable def IndSets (H : Hypergraph V) : Finset (Finset V) :=
  by classical exact (univ : Finset V).powerset.filter fun S => Independent H S

theorem mem_indSets {S : Finset V} :
    S ∈ IndSets H ↔ Independent H S := by
  classical
  simp [IndSets]

noncomputable def IndVectors (H : Hypergraph V) : Finset (V → ℝ) :=
  by classical exact (IndSets H).image Incidence

theorem mem_indVectors (S : Finset V) (hS : Independent H S) :
    Incidence S ∈ IndVectors H := by
  classical
  exact mem_image.mpr ⟨S,mem_indSets.mpr hS,rfl⟩

theorem functional_coordinates (f : StrongDual ℝ (V → ℝ)) (z : V → ℝ) :
    f z = ∑ v, z v * f (Pi.single v 1) := by
  classical
  have hsum : (∑ v, z v • (Pi.single v (1 : ℝ) : V → ℝ)) = z := by
    ext x
    simp [Pi.single_apply,Finset.sum_apply]
  calc
    f z = f (∑ v, z v • (Pi.single v (1 : ℝ) : V → ℝ)) := congrArg f hsum.symm
    _ = _ := by simp [map_sum]

/-- Negative coordinates of a separating functional can be deleted from
an independent set. This uses exactly the hereditary property. -/
theorem functional_positive_part (f : StrongDual ℝ (V → ℝ)) (S : Finset V) :
    f (Incidence (S.filter fun v => 0 ≤ f (Pi.single v 1))) =
      wt (fun v => max (f (Pi.single v 1)) 0) S := by
  classical
  let q : V → ℝ := fun v => f (Pi.single v 1)
  let T := S.filter fun v => 0 ≤ q v
  change f (Incidence T) = wt (fun v => max (q v) 0) S
  rw [functional_coordinates]
  change (∑ v, Incidence T v * q v) = ∑ v ∈ S, max (q v) 0
  rw [← sum_subset (subset_univ S) (fun v _ hv => by simp [Incidence,T,hv])]
  apply sum_congr rfl
  intro v hv
  by_cases hn : 0 ≤ q v
  · simp [Incidence,T,hv,hn]
  · have hlt : q v ≤ 0 := le_of_lt (lt_of_not_ge hn)
    simp [Incidence,T,hv,hn,max_eq_right hlt]

/-- Finite-dimensional separation implies the constant vector 1/(3t)
belongs to the convex hull of independent-set incidence vectors. -/
theorem constant_mem_hull {t : ℕ} (ht : 1 ≤ t) (h : WeightedTarget H t) :
    (fun _ : V => (3*(t:ℝ))⁻¹) ∈ convexHull ℝ (↑(IndVectors H) : Set (V → ℝ)) := by
  classical
  let b : ℝ := 3*(t:ℝ)
  have hb : 0 < b := by positivity
  let z : V → ℝ := fun _ => b⁻¹
  change z ∈ convexHull ℝ (↑(IndVectors H) : Set (V → ℝ))
  by_contra hn
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((IndVectors H).finite_toSet.isClosed_convexHull ℝ) hn
  let q : V → ℝ := fun v => f (Pi.single v 1)
  let w : V → ℝ := fun v => max (q v) 0
  have hw : ∀ v, 0 ≤ w v := fun v => le_max_right _ _
  obtain ⟨S,hS,hwt⟩ := heavy_independent ht h w hw
  let T := S.filter fun v => 0 ≤ q v
  have hT : Independent H T := independent_mono hS (filter_subset _ _)
  have hfv := hf (Incidence T) (subset_convexHull ℝ _ (mem_indVectors T hT))
  have heq : f (Incidence T) = wt w S := functional_positive_part f S
  have hle : f z ≤ wt w (univ : Finset V) / b := by
    rw [functional_coordinates]
    change (∑ v, b⁻¹ * q v) ≤ wt w (univ : Finset V) / b
    calc
      _ ≤ ∑ v, b⁻¹ * w v :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hb.le)
      _ = _ := by rw [← mul_sum,wt,div_eq_mul_inv,mul_comm]
  have hwt' : wt w (univ : Finset V) / b ≤ wt w S := by
    apply (div_le_iff₀ hb).mpr
    simpa [b,mul_comm] using hwt
  linarith

/-- Extract the primal fractional coloring with total weight ≤ 3t.
This is a proof of feasibility, not merely the dual inequality. -/
theorem fractional_of_weighted {t : ℕ} (ht : 1 ≤ t) (h : WeightedTarget H t) :
    FractionalCover H (3*t) := by
  classical
  let b : ℝ := 3*(t:ℝ)
  have hb : 0 < b := by positivity
  have hz := constant_mem_hull ht h
  change (fun _ : V => b⁻¹) ∈ convexHull ℝ (↑(IndVectors H) : Set (V → ℝ)) at hz
  obtain ⟨a,ha,hsum,hcoord⟩ := (Finset.mem_convexHull').mp hz
  let weights : Finset V → ℝ := fun S =>
    if Independent H S then b * a (Incidence S) else 0
  have hsum_sets : ∑ S ∈ IndSets H, a (Incidence S) = 1 := by
    rw [← sum_image (g := Incidence) (f := a) (fun x _ y _ hxy => incidence_injective hxy)]
    exact hsum
  have hcoords (v : V) : ∑ S ∈ IndSets H, a (Incidence S) * Incidence S v = b⁻¹ := by
    have hh := congrFun hcoord v
    have hh' : ∑ z ∈ IndVectors H, a z * z v = b⁻¹ := by
      simpa [Finset.sum_apply] using hh
    rw [← sum_image (g := Incidence) (f := fun z => a z * z v)
      (fun x _ y _ hxy => incidence_injective hxy)]
    exact hh'
  refine ⟨weights,?_,?_,?_,?_⟩
  · intro S
    by_cases hS : Independent H S
    · simp [weights,hS,mul_nonneg hb.le (ha _ (mem_indVectors S hS))]
    · simp [weights,hS]
  · intro S hS; simp [weights,hS]
  · intro v
    have hsplit : ∑ S ∈ IndSets H, a (Incidence S) * Incidence S v =
        ∑ S ∈ (IndSets H).filter (fun S => v ∈ S), a (Incidence S) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro S _
      by_cases hv : v ∈ S <;> simp [Incidence,hv]
    have hsumv := hcoords v
    rw [hsplit] at hsumv
    have heq : ((univ : Finset V).powerset.filter (fun S => v ∈ S)).filter
        (fun S => Independent H S) = (IndSets H).filter (fun S => v ∈ S) := by
      ext S
      simp only [IndSets,mem_filter]
      tauto
    change 1 ≤ ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ S), weights S
    unfold weights
    rw [← sum_filter,heq,← mul_sum,hsumv]
    rw [mul_inv_cancel₀ hb.ne']
  · change (∑ S ∈ (univ : Finset V).powerset, weights S) ≤ b
    unfold weights
    rw [← sum_filter]
    change (∑ S ∈ IndSets H, b * a (Incidence S)) ≤ b
    rw [← mul_sum,hsum_sets,mul_one]

theorem fractional_bound (hH : Admissible H)
    {t : ℕ} (ht : 1 ≤ t) (hn : ¬ CliqueMinor H (t+1)) :
    FractionalCover H (3*t) :=
  fractional_of_weighted ht (weighted_bound hH ht hn)

theorem paper_theorem : PaperTarget (V := V) := by
  intro H t ht hH hn
  exact ⟨ordinary_bound hH ht hn,weighted_bound hH ht hn,fractional_bound hH ht hn⟩

end Steiner
