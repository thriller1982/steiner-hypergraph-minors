module
public import Steiner.Packing
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C : Finset V}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Type*} [DecidableEq G]

/-- Every nonempty slot represents one branch. Branches with equal group
labels form one clique model. Branches in different models may overlap. -/
def BoundaryModel (H : Hypergraph V) (C : Finset V)
    (B : ι → Finset V) (g : ι → G) : Prop :=
  (∀ i, Disjoint (B i) C) ∧
  (∀ i, (B i).Nonempty → Connected H (B i)) ∧
  (∀ i j, i ≠ j → g i = g j → Disjoint (B i) (B j)) ∧
  (∀ i j, i ≠ j → g i = g j → (B i).Nonempty → (B j).Nonempty → Touch H (B i) (B j))

def Extend (B : ι → Finset V) (A : Finset ι) (W : Finset V) : ι → Finset V :=
  fun i => if i ∈ A then B i ∪ W else B i

theorem extend_mono {B : ι → Finset V} {A : Finset ι} {W : Finset V} (i : ι) :
    B i ⊆ Extend B A W i := by
  unfold Extend
  split
  · exact subset_union_left
  · rfl

theorem extend_at {B : ι → Finset V} {A : Finset ι} {W : Finset V} {i : ι}
    (hi : i ∈ A) : W ⊆ Extend B A W i := by
  simp [Extend,hi]

theorem model_restrict {B : ι → Finset V} {g : ι → G}
    (h : BoundaryModel H C B g) {D : Finset V} (hd : D ⊆ C) :
    BoundaryModel H D B g :=
  ⟨fun i => (h.1 i).mono_right hd,h.2.1,h.2.2.1,h.2.2.2⟩

theorem model_empty (C : Finset V) (g : ι → G) :
    BoundaryModel H C (fun _ : ι => ∅) g := by
  simp [BoundaryModel]

/-- A batch absorbs the same W in at most one slot per model. The group
of a previously empty slot may be chosen at insertion. No disjointness
between distinct models is imposed. -/
theorem model_extend_of_connected {B : ι → Finset V} {g g' : ι → G}
    (h : BoundaryModel H C B g) {A : Finset ι} {W : Finset V}
    (hWC : W ⊆ C)
    (hlabel : ∀ i, (B i).Nonempty → g' i = g i)
    (hunique : ∀ i ∈ A, ∀ j ∈ A, g' i = g' j → i = j)
    (hconnect : ∀ i ∈ A, Connected H (B i ∪ W))
    (hnew : ∀ i ∈ A, B i = ∅ → ∀ j, (B j).Nonempty →
      g' i = g' j → Touch H W (B j)) :
    BoundaryModel H (C \ W) (Extend B A W) g' := by
  classical
  have hd : Disjoint W (C \ W) := by
    rw [disjoint_left]
    exact fun x hx hy => (mem_sdiff.mp hy).2 hx
  have hbW (i : ι) : Disjoint (B i) W := (h.1 i).mono_right hWC
  have hold : ∀ i j, i ≠ j → g' i = g' j → Disjoint (B i) (B j) := by
    intro i j hij heg
    by_cases hi : (B i).Nonempty
    · by_cases hj : (B j).Nonempty
      · exact h.2.2.1 i j hij (by rwa [hlabel i hi,hlabel j hj] at heg)
      · have hj' : B j = ∅ := by simpa using hj
        simp [hj']
    · have hi' : B i = ∅ := by simpa using hi
      simp [hi']
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    unfold Extend
    split
    · exact disjoint_union_left.mpr ⟨(h.1 i).mono_right sdiff_subset,hd⟩
    · exact (h.1 i).mono_right sdiff_subset
  · intro i hi
    by_cases hia : i ∈ A
    · simp [Extend,hia]
      exact hconnect i hia
    · simp [Extend,hia] at hi ⊢
      exact h.2.1 i hi
  · intro i j hij heg
    unfold Extend
    split
    · rename_i hi
      split
      · rename_i hj
        exact False.elim (hij (hunique i hi j hj heg))
      · exact disjoint_union_left.mpr ⟨hold i j hij heg,(hbW j).symm⟩
    · split
      · exact disjoint_union_right.mpr ⟨hold i j hij heg,hbW i⟩
      · exact hold i j hij heg
  · intro i j hij heg hi hj
    by_cases hiold : (B i).Nonempty
    · by_cases hjold : (B j).Nonempty
      · exact touch_mono (h.2.2.2 i j hij
          (by rwa [hlabel i hiold,hlabel j hjold] at heg) hiold hjold)
          (extend_mono i) (extend_mono j)
      · have hjA : j ∈ A := by
          by_contra hn
          exact hjold (by simpa [Extend,hn] using hj)
        have eq : B j = ∅ := by simpa using hjold
        exact touch_mono (touch_symm (hnew j hjA eq i hiold heg.symm))
          (extend_mono i) (extend_at hjA)
    · have hiA : i ∈ A := by
        by_contra hn
        exact hiold (by simpa [Extend,hn] using hi)
      have eq : B i = ∅ := by simpa using hiold
      by_cases hjold : (B j).Nonempty
      · exact touch_mono (hnew i hiA eq j hjold heg) (extend_at hiA) (extend_mono j)
      · have hjA : j ∈ A := by
          by_contra hn
          exact hjold (by simpa [Extend,hn] using hj)
        exact False.elim (hij (hunique i hiA j hjA heg))

theorem model_extend {B : ι → Finset V} {g g' : ι → G}
    (h : BoundaryModel H C B g) {A : Finset ι} {W : Finset V}
    (hWC : W ⊆ C) (hW : Connected H W)
    (hlabel : ∀ i, (B i).Nonempty → g' i = g i)
    (hunique : ∀ i ∈ A, ∀ j ∈ A, g' i = g' j → i = j)
    (habsorb : ∀ i ∈ A, (B i).Nonempty → Touch H (B i) W)
    (hnew : ∀ i ∈ A, B i = ∅ → ∀ j, (B j).Nonempty →
      g' i = g' j → Touch H W (B j)) :
    BoundaryModel H (C \ W) (Extend B A W) g' := by
  apply model_extend_of_connected h hWC hlabel hunique ?_ hnew
  intro i hi
  by_cases hb : (B i).Nonempty
  · exact connected_union_touch (h.2.1 i hb) hW (habsorb i hi hb)
  · have eq : B i = ∅ := by simpa using hb
    simpa [eq] using hW

/-- Drop slots which have no boundary traces, retaining clique models. -/
noncomputable def Trim (H : Hypergraph V) (C : Finset V)
    (B : ι → Finset V) : ι → Finset V :=
  fun i => if (Forbidden H (B i) C).Nonempty then B i else ∅

theorem model_trim {B : ι → Finset V} {g : ι → G}
    (h : BoundaryModel H C B g) : BoundaryModel H C (Trim H C B) g := by
  classical
  have hsub : ∀ i, Trim H C B i ⊆ B i := by
    intro i; unfold Trim; split <;> simp
  have heq : ∀ i, (Trim H C B i).Nonempty → Trim H C B i = B i := by
    intro i hi
    by_cases hs : (Forbidden H (B i) C).Nonempty
    · simp [Trim,hs]
    · simp [Trim,hs] at hi
  refine ⟨fun i => (h.1 i).mono_left (hsub i),?_,?_,?_⟩
  · intro i hi
    rw [heq i hi]
    exact h.2.1 i (hi.mono (hsub i))
  · intro i j hij hg
    exact (h.2.2.1 i j hij hg).mono (hsub i) (hsub j)
  · intro i j hij hg hi hj
    rw [heq i hi,heq j hj]
    exact h.2.2.2 i j hij hg (hi.mono (hsub i)) (hj.mono (hsub j))

end Steiner
