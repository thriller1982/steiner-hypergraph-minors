module
public import Steiner.Assign

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Type*} [DecidableEq G]
variable {K : Type*} [Fintype K] [DecidableEq K]

def Reduced (H : Hypergraph V) (C : Finset V) (B : ι → Finset V) : Prop :=
  ∀ i Y, Trace H (B i) C Y → ∃ x ∈ Y, x ∈ Forbidden H (B i) C

def Marked (H : Hypergraph V) (C : Finset V) (B : ι → Finset V) : Prop :=
  ∀ i, (B i).Nonempty → (Forbidden H (B i) C).Nonempty

theorem marked_trim (H : Hypergraph V) (C : Finset V) (B : ι → Finset V) :
    Marked H C (Trim H C B) := by
  classical
  intro i hi
  by_cases hn : (Forbidden H (B i) C).Nonempty
  · simp [Trim,hn]
  · simp [Trim,hn] at hi

theorem reduced_trim {C : Finset V} {B : ι → Finset V}
    (h : Reduced H C B) : Reduced H C (Trim H C B) := by
  classical
  intro i Y hy
  by_cases hn : (Forbidden H (B i) C).Nonempty
  · simpa [Trim,hn] using h i Y (by simpa [Trim,hn] using hy)
  · have := trace_owner_nonempty hy
    simp [Trim,hn] at this

theorem restore_trim {C : Finset V} {B : ι → Finset V} {g : ι → G}
    (hH : Admissible H) (hM : BoundaryModel H C B g)
    (hred : Reduced H C B) {owner : K → ι} {I : K → Finset V}
    (hp : Packing H C (Trim H C B ∘ owner) I) :
    Packing H C (B ∘ owner) I := by
  classical
  refine ⟨hp.1,?_,hp.2.2⟩
  intro c
  by_cases hn : (Forbidden H (B (owner c)) C).Nonempty
  · simpa [Function.comp_def,Trim,hn] using hp.2.1 c
  · apply compatible_of_singleton_traces (hp.1 c) (hM.1 (owner c))
      (compatible_independent hH (hp.2.1 c)) (hred (owner c))
    have heq : Forbidden H (B (owner c)) C = ∅ := by simpa using hn
    simp [heq]

theorem marked_touch {C : Finset V} {B : ι → Finset V}
    (hm : Marked H C B) : ∀ i, (B i).Nonempty → Touch H (B i) C := by
  intro i hi
  obtain ⟨x,hx⟩ := hm i hi
  exact trace_touch (mem_forbidden.mp hx).2

/-- A local recursive step constructs a satisfactory packing on a
nonempty removed region W and an admissible boundary for the remainder.
All old owner branches and colored portions are contained in the
corresponding new branches. -/
def LocalProgress (H : Hypergraph V) (C : Finset V)
    (B : ι → Finset V) (_g : ι → G) (owner : K → ι)
    (Goal : Finset V → (K → Finset V) → Prop) : Prop :=
  ∃ W ⊆ C, W.Nonempty ∧ ∃ (B' : ι → Finset V) (g' : ι → G) (X : K → Finset V),
    BoundaryModel H (C \ W) B' g' ∧ Packing H W (B ∘ owner) X ∧ Goal W X ∧
    ∀ c, B (owner c) ∪ X c ⊆ B' (owner c)

def Solved (H : Hypergraph V) (C : Finset V) (B : ι → Finset V)
    (owner : K → ι) (Goal : Finset V → (K → Finset V) → Prop) : Prop :=
  ∃ I : K → Finset V, Packing H C (B ∘ owner) I ∧ Goal C I

/-- The shared well-founded induction for ordinary coloring and weighted
selection. Its local progress hypotheses are discharged separately by
the appropriate palette/branch assignment; they are not added as
hypotheses of the paper's main theorem. -/
theorem solve_recursion (hH : Admissible H) (owner : K → ι)
    (Goal : Finset V → (K → Finset V) → Prop)
    (hzero : Goal ∅ (fun _ => ∅))
    (hcombine : ∀ {W D : Finset V} {X Y : K → Finset V}, Disjoint W D →
      (∀ c, X c ⊆ W) → (∀ c, Y c ⊆ D) → Goal W X → Goal D Y →
        Goal (W ∪ D) (fun c => X c ∪ Y c))
    (htraceStep : ∀ C B (g : ι → G), BoundaryModel H C B g →
      ∀ i Y, MinimalTrace H (B i) C Y → 2 ≤ Y.card →
        LocalProgress H C B g owner Goal)
    (hconnectedStep : ∀ C B (g : ι → G), BoundaryModel H C B g →
      Connected H C → Reduced H C B → Marked H C B →
        LocalProgress H C B g owner Goal)
    (C : Finset V) (B : ι → Finset V) (g : ι → G) (hM : BoundaryModel H C B g) :
    Solved H C B owner Goal := by
  classical
  induction eqn : C.card using Nat.strong_induction_on generalizing C B g with
  | ind n ih =>
    have useProgress {A : ι → Finset V} {a : ι → G}
        (hp : LocalProgress H C A a owner Goal) : Solved H C A owner Goal := by
      obtain ⟨W,hWC,hW,A',a',X,hM',hX,hGX,hAX⟩ := hp
      have hd : (C \ W).card < n := by
        have hcard := card_sdiff_of_subset hWC
        have hpos := card_pos.mpr hW
        have hle := card_le_card hWC
        omega
      obtain ⟨Y,hY,hGY⟩ := ih _ hd (C \ W) A' a' hM' rfl
      have hdis : Disjoint W (C \ W) := by
        rw [disjoint_left]
        exact fun x hx hy => (mem_sdiff.mp hy).2 hx
      have heq : W ∪ (C \ W) = C := union_sdiff_of_subset hWC
      have hpack := packing_glue hX hY hdis hAX
      have hgoal := hcombine hdis hX.1 hY.1 hGX hGY
      rw [heq] at hpack hgoal
      exact ⟨_,hpack,hgoal⟩
    by_cases hCe : C = ∅
    · subst C
      exact ⟨fun _ => ∅,(packing_empty (H := H) (B ∘ owner)).1,hzero⟩
    · by_cases hr : Reduced H C B
      · by_cases hc : Connected H C
        · have hMt := model_trim hM
          have hrt := reduced_trim hr
          have hmarked := marked_trim H C B
          obtain ⟨I,hI,hG⟩ := useProgress (hconnectedStep C _ g hMt hc hrt hmarked)
          exact ⟨I,restore_trim hH hM hr hI,hG⟩
        · have hcn : C.Nonempty := ne_empty_iff_nonempty.mp hCe
          unfold Connected at hc
          push Not at hc
          obtain ⟨A,hAC,hA,hD,hcross⟩ := hc hcn
          let D := C \ A
          have hDC : D ⊆ C := sdiff_subset
          have hdis : Disjoint A D := by
            rw [disjoint_left]; exact fun x hx hy => (mem_sdiff.mp hy).2 hx
          have heq : A ∪ D = C := union_sdiff_of_subset hAC
          have hAlt : A.card < n := by
            have hh := card_sdiff_of_subset hAC
            have hp := card_pos.mpr hD
            have hle := card_le_card hAC
            omega
          have hDlt : D.card < n := by
            have hh := card_sdiff_of_subset hAC
            have hp := card_pos.mpr hA
            have hle := card_le_card hAC
            dsimp [D]; omega
          obtain ⟨X,hX,hGX⟩ := ih _ hAlt A B g (model_restrict hM hAC) rfl
          obtain ⟨Y,hY,hGY⟩ := ih _ hDlt D B g (model_restrict hM hDC) rfl
          have hnc : ¬ Crosses H C A := by
            rintro ⟨e,he,hes,hm,hr⟩
            exact not_nonempty_empty (hcross e he hes hm ▸ hr)
          have hp := packing_split_combine hH heq hdis hnc
            (fun c => hM.1 (owner c)) (fun c => hr (owner c)) hX hY
          have hgoal := hcombine hdis hX.1 hY.1 hGX hGY
          rw [heq] at hgoal
          exact ⟨_,hp,hgoal⟩
      · have hb : ∃ i Y, MinimalTrace H (B i) C Y ∧ 2 ≤ Y.card := by
          by_contra hn
          push Not at hn
          apply hr
          intro i
          rcases trace_reduction H (B i) C with h | ⟨Y,hmin,hcard⟩
          · exact h
          · exact False.elim (by have := hn i Y hmin; omega)
        obtain ⟨i,Y,hmin,hcard⟩ := hb
        exact useProgress (htraceStep C B g hM i Y hmin hcard)

end Steiner
