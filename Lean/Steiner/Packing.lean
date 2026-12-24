module
public import Steiner.Boundary
public import Steiner.Targets
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C : Finset V}
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Every color class has an owner; inactive colors have empty owners.
The owner branch may contain edges but is disjoint from the region. -/
def Packing (H : Hypergraph V) (C : Finset V)
    (B : K → Finset V) (I : K → Finset V) : Prop :=
  (∀ c, I c ⊆ C) ∧ (∀ c, Compatible H (B c) (I c)) ∧
  (∀ c d, c ≠ d → Disjoint (I c) (I d))

def Cover (C : Finset V) (I : K → Finset V) : Prop :=
  ∀ x ∈ C, ∃ c, x ∈ I c

def Large (C : Finset V) (w : V → ℝ) (I : K → Finset V) : Prop :=
  wt w C ≤ 3 * ∑ c, wt w (I c)

theorem packing_empty (B : K → Finset V) :
    Packing H ∅ B (fun _ => ∅) ∧ Cover (∅ : Finset V) (fun _ : K => ∅) := by
  simp [Packing,Cover,Compatible]

theorem packing_glue {D W : Finset V} {B B' X Y : K → Finset V}
    (hWX : Packing H W B X) (hDY : Packing H D B' Y)
    (hd : Disjoint W D) (hB : ∀ c, B c ∪ X c ⊆ B' c) :
    Packing H (W ∪ D) B (fun c => X c ∪ Y c) := by
  refine ⟨?_,?_,?_⟩
  · intro c
    exact union_subset_union (hWX.1 c) (hDY.1 c)
  · intro c
    exact compatible_glue (hWX.2.1 c) (hDY.2.1 c) (hB c)
  · intro c d hcd
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hWX.2.2 c d hcd,hd.mono (hWX.1 c) (hDY.1 d)⟩,
      ⟨hd.symm.mono (hDY.1 c) (hWX.1 d),hDY.2.2 c d hcd⟩⟩

theorem cover_glue {W D : Finset V} {X Y : K → Finset V}
    (hWX : Cover W X) (hDY : Cover D Y) :
    Cover (W ∪ D) (fun c => X c ∪ Y c) := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨c,hc⟩ := hWX x hx
    exact ⟨c,mem_union_left _ hc⟩
  · obtain ⟨c,hc⟩ := hDY x hx
    exact ⟨c,mem_union_right _ hc⟩

theorem large_empty (w : V → ℝ) :
    Large ∅ w (fun _ : K => ∅) := by
  simp [Large,wt]

theorem large_glue {W D : Finset V} {w : V → ℝ} {X Y : K → Finset V}
    (hWX : Large W w X) (hDY : Large D w Y)
    (hd : Disjoint W D) (hXY : ∀ c, Disjoint (X c) (Y c)) :
    Large (W ∪ D) w (fun c => X c ∪ Y c) := by
  have hh : ∀ c, wt w (X c ∪ Y c) = wt w (X c) + wt w (Y c) :=
    fun c => sum_union (hXY c)
  unfold Large at *
  simp_rw [hh, sum_add_distrib]
  have hd' : wt w (W ∪ D) = wt w W + wt w D := sum_union hd
  rw [hd']
  linarith


/-- Singleton traces forbidden on the full region are still forbidden
in any subregion containing the vertex. -/
theorem forbidden_avoided {B C S : Finset V} (_hBC : Disjoint B C)
    (_hSC : S ⊆ C) (h : Compatible H B S) :
    Disjoint S (Forbidden H B C) := by
  rw [disjoint_left]
  intro x hx hxF
  obtain ⟨hxC,e,he,heBC,_,hetrace,_⟩ := mem_forbidden.mp hxF
  have heBS : e ⊆ B ∪ S := by
    intro y hy
    rcases mem_union.mp (heBC hy) with hyB | hyC
    · exact mem_union_left _ hyB
    · have hys : y ∈ ({x} : Finset V) := hetrace ▸ mem_inter.mpr ⟨hy,hyC⟩
      exact mem_union_right _ (by simpa [mem_singleton.mp hys] using hx)
  have heX : x ∈ e := (mem_inter.mp (show x ∈ e ∩ C by rw [← hetrace]; simp)).1
  exact disjoint_left.mp (h e he heBS) heX hx

theorem packing_split_combine {A D : Finset V} {B : K → Finset V} {X Y : K → Finset V}
    (hH : Admissible H) (hAD : A ∪ D = C) (hd : Disjoint A D)
    (hc : ¬ Crosses H C A)
    (hBC : ∀ c, Disjoint (B c) C)
    (htrace : ∀ c T, Trace H (B c) C T → ∃ x ∈ T, x ∈ Forbidden H (B c) C)
    (hX : Packing H A B X) (hY : Packing H D B Y) :
    Packing H C B (fun c => X c ∪ Y c) := by
  classical
  have hAC : A ⊆ C := hAD ▸ subset_union_left
  have hDC : D ⊆ C := hAD ▸ subset_union_right
  refine ⟨?_,?_,?_⟩
  · intro c
    exact union_subset (hX.1 c |>.trans hAC) (hY.1 c |>.trans hDC)
  · intro c
    have hXC := (hX.1 c).trans hAC
    have hYC := (hY.1 c).trans hDC
    refine compatible_of_singleton_traces (union_subset hXC hYC) (hBC c) ?_ (htrace c) ?_
    · intro e he hes
      have heC : e ⊆ C := hes.trans (union_subset hXC hYC)
      by_cases heA : e ⊆ A
      · apply compatible_independent hH (hX.2.1 c) e he
        intro x hx
        rcases mem_union.mp (hes hx) with hxX | hxY
        · exact hxX
        · exact False.elim (disjoint_left.mp hd (heA hx) (hY.1 c hxY))
      · have heD : e ⊆ D := by
          by_contra hn
          obtain ⟨x,hxe,hxa⟩ := not_subset.mp heA
          obtain ⟨y,hye,hyd⟩ := not_subset.mp hn
          have hya : y ∈ A := by
            rcases mem_union.mp (hAD.symm ▸ heC hye) with ha | hd
            · exact ha
            · exact False.elim (hyd hd)
          exact hc ⟨e,he,heC,⟨y,mem_inter.mpr ⟨hye,hya⟩⟩,
            ⟨x,mem_inter.mpr ⟨hxe,mem_sdiff.mpr ⟨heC hxe,hxa⟩⟩⟩⟩
        apply compatible_independent hH (hY.2.1 c) e he
        intro x hx
        rcases mem_union.mp (hes hx) with hxX | hxY
        · exact False.elim (disjoint_left.mp hd (hX.1 c hxX) (heD hx))
        · exact hxY
    · exact disjoint_union_left.mpr ⟨forbidden_avoided (hBC c) hXC (hX.2.1 c),
        forbidden_avoided (hBC c) hYC (hY.2.1 c)⟩
  · intro c d hcd
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hX.2.2 c d hcd,hd.mono (hX.1 c) (hY.1 d)⟩,
      ⟨hd.symm.mono (hY.1 c) (hX.1 d),hY.2.2 c d hcd⟩⟩

end Steiner
