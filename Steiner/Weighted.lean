module
public import Steiner.Ordinary

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C W : Finset V}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lightest_remove {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hcard : 2 ≤ W.card) :
    ∃ S ⊂ W, wt w W ≤ 3 * wt w S := by
  classical
  have hn : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,hmin⟩ := exists_min_image W w hn
  let S := W \ {x}
  have hsub : S ⊆ W := sdiff_subset
  have hproper : S ⊂ W := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
    intro heq
    have hh : x ∈ S := by rw [heq]; exact hx
    simp [S] at hh
  have hc : S.card = W.card - 1 := by
    simp [S,card_sdiff_of_subset (singleton_subset_iff.mpr hx)]
  obtain ⟨y,hy⟩ : S.Nonempty := card_pos.mp (by omega)
  have hxy := hmin y (hsub hy)
  have hys : w y ≤ wt w S := single_le_sum (fun a _ => hw a) hy
  have heq : {x} ∪ S = W := union_sdiff_of_subset (singleton_subset_iff.mpr hx)
  have hdis : Disjoint ({x} : Finset V) S := by simp [S]
  have hsum : wt w W = w x + wt w S := by
    rw [← heq,wt,sum_union hdis,sum_singleton]
    rfl
  have hnon := wt_nonneg w hw S
  exact ⟨S,hproper,by linarith⟩

theorem partition_weight {w : V → ℝ} {J : Type*} [Fintype J] [DecidableEq J]
    {I : J → Finset V} (hp : Partition W I) :
    wt w W = ∑ j, wt w (I j) := by
  classical
  have heq : (univ : Finset J).biUnion I = W := by
    ext x; simp only [mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj⟩; exact hp.1 j hj
    · exact hp.2.1 _
  rw [← heq,wt,sum_biUnion]
  · rfl
  · intro i _ j _ hij; exact hp.2.2 i j hij

theorem heavy_part {w : V → ℝ} {I : Fin 3 → Finset V}
    (hp : Partition W I) : ∃ j, wt w W ≤ 3 * wt w (I j) := by
  classical
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin 3)) (fun k => wt w (I k))
    ⟨0,mem_univ 0⟩
  refine ⟨j,?_⟩
  rw [partition_weight hp]
  calc
    _ ≤ ∑ _k : Fin 3, wt w (I j) := sum_le_sum hj
    _ = _ := by simp

def singleEmbed (i : ι) : Unit ↪ ι :=
  ⟨fun _ => i,fun a b _ => Subsingleton.elim a b⟩

theorem weighted_local {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {B B' : ι → Finset V} {g g' : ι → Fin 1}
    (hWC : W ⊆ C) (hW : W.Nonempty)
    (hM' : BoundaryModel H (C \ W) B' g')
    (i : ι) {S : Finset V} (hSW : S ⊆ W)
    (hcompat : Compatible H (B i) S)
    (hwt : wt w W ≤ 3 * wt w S)
    (hB : ∀ i, B i ⊆ B' i) (hS : S ⊆ B' i) :
    LocalProgress H C B g (id : ι → ι) (fun C I => Large C w I) := by
  classical
  let E := singleEmbed i
  let J : Unit → Finset V := fun _ => S
  let X := Assign E J
  have hp : Packing H W B X := packing_assign E J (fun _ => hSW)
    (fun _ => hcompat) (fun a b h => False.elim (h (Subsingleton.elim a b)))
  have hlarge : Large W w X := by
    have hge := wt_assign_ge w hw E J ()
    unfold Large
    change wt w W ≤ 3 * ∑ c, wt w (X c)
    change wt w S ≤ ∑ c, wt w (X c) at hge
    linarith
  refine ⟨W,hWC,hW,B',g',X,hM',hp,hlarge,?_⟩
  exact assign_owner_inclusion E J hB (fun _ => hS)

theorem weighted_trace_step (hS : Sperner H) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {B : ι → Finset V} {g : ι → Fin 1} (hM : BoundaryModel H C B g)
    (i : ι) {W : Finset V} (hmin : MinimalTrace H (B i) C W)
    (hcard : 2 ≤ W.card) :
    LocalProgress H C B g (id : ι → ι) (fun C I => Large C w I) := by
  classical
  have hWC := trace_subset hmin.1
  have hW := trace_nonempty hmin.1
  have hBi := trace_owner_nonempty hmin.1
  have hind := trace_independent hS (hM.1 i) hmin.1
  obtain ⟨S,hproper,hwt⟩ := lightest_remove hw hcard
  let B' := Extend B {i} W
  have hM' : BoundaryModel H (C \ W) B' g := by
    apply model_extend_of_connected hM hWC (fun _ _ => rfl)
    · intro a ha b hb _
      exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
    · intro a ha
      have ea := mem_singleton.mp ha
      subst a
      exact trace_absorb_connected (hM.2.1 i hBi) hmin.1
    · intro a ha hzero _ _ _
      have ea := mem_singleton.mp ha
      subst a
      simp [hzero] at hBi
  exact weighted_local hw hWC hW hM' i (le_of_lt hproper)
    (compatible_of_minimal_trace (hM.1 i) hWC hproper
      (independent_mono hind (le_of_lt hproper)) hmin.2) hwt
    (fun c => extend_mono c) ((le_of_lt hproper).trans (extend_at (mem_singleton_self i)))

theorem weighted_free_step (hH : Admissible H) (hS : Sperner H)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {B : ι → Finset V} {g : ι → Fin 1} (hM : BoundaryModel H C B g)
    {i : ι} (hfree : B i = ∅)
    (hsmall : SmallHit H C (MarksOf H C B g 0)) :
    LocalProgress H C B g (id : ι → ι) (fun C I => Large C w I) := by
  classical
  obtain ⟨W,hWC,hsmall,hHits⟩ := hsmall
  have hW := small_nonempty hH hsmall
  have hcW := small_connected hW hsmall
  let B' := Extend B {i} W
  have hM' : BoundaryModel H (C \ W) B' g := by
    apply model_extend hM hWC hcW (fun _ _ => rfl)
    · intro k hk j hj _
      exact (mem_singleton.mp hk).trans (mem_singleton.mp hj).symm
    · intro j hj hjne
      have eq := mem_singleton.mp hj
      subst j
      simp [hfree] at hjne
    · intro j hj _ k hk _
      exact touch_symm (marks_hit_touches hHits k hk (Subsingleton.elim _ _))
  have hex : ∃ S ⊆ W, Independent H S ∧ wt w W ≤ 3 * wt w S := by
    rcases hsmall with hone | he
    · refine ⟨W,Subset.rfl,?_,?_⟩
      · obtain ⟨x,rfl⟩ := card_eq_one.mp hone
        exact independent_singleton hH x
      · have := wt_nonneg w hw W
        linarith
    · obtain ⟨S,hpr,hwt⟩ := lightest_remove hw (hH W he)
      exact ⟨S,le_of_lt hpr,independent_proper_edge hS he hpr,hwt⟩
  obtain ⟨S,hSW,hind,hwt⟩ := hex
  have hcomp : Compatible H (B i) S := by
    rw [hfree]; exact compatible_emptyOwner hind
  exact weighted_local hw hWC hW hM' i hSW hcomp hwt
    (fun c => extend_mono c) (hSW.trans (extend_at (mem_singleton_self i)))

theorem weighted_join_step {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {B : ι → Finset V} {g : ι → Fin 1}
    (hM : BoundaryModel H C B g) (hred : Reduced H C B)
    {i j : ι} (hi : (B i).Nonempty) (hj : (B j).Nonempty)
    (hjoin : JoinWitness H C (Forbidden H (B i) C) (Forbidden H (B j) C)) :
    LocalProgress H C B g (id : ι → ι) (fun C I => Large C w I) := by
  classical
  obtain ⟨W,hWC,hW,hL,hR,J,hpart,hind,hLI,hRI⟩ := hjoin
  obtain ⟨k,hk⟩ := heavy_part (w := w) hpart
  let a := if k = 0 then j else i
  have ha : (B a).Nonempty := by
    unfold a; split <;> assumption
  have htA : Touch H (B a) W := by
    unfold a
    split
    · obtain ⟨x,hx⟩ := hR
      exact touch_of_forbidden_member (mem_inter.mp hx).2 (mem_inter.mp hx).1
    · obtain ⟨x,hx⟩ := hL
      exact touch_of_forbidden_member (mem_inter.mp hx).2 (mem_inter.mp hx).1
  have hav : Disjoint (J k) (Forbidden H (B a) C) := by
    by_cases hk0 : k = 0
    · subst k
      simp only [a,ite_true]
      rw [disjoint_left]
      intro x hx hxR
      exact disjoint_left.mp hRI (mem_inter.mpr ⟨hpart.1 0 hx,hxR⟩) hx
    · simp only [a,hk0,ite_false]
      rw [disjoint_left]
      intro x hx hxL
      exact disjoint_left.mp (hpart.2.2 k 0 hk0) hx
        (hLI (mem_inter.mpr ⟨hpart.1 k hx,hxL⟩))
  let B' := Extend B {a} W
  have hM' : BoundaryModel H (C \ W) B' g := by
    apply model_extend hM hWC hW (fun _ _ => rfl)
    · intro b hb c hc _
      exact (mem_singleton.mp hb).trans (mem_singleton.mp hc).symm
    · intro b hb _
      have eq := mem_singleton.mp hb
      subst b
      exact htA
    · intro b hb heq _ _ _
      have eq := mem_singleton.mp hb
      subst b
      simp [heq] at ha
  exact weighted_local hw hWC hW.1 hM' a (hpart.1 k)
    (compatible_of_singleton_traces ((hpart.1 k).trans hWC)
      (hM.1 a) (hind k) (hred a) hav) hk
    (fun c => extend_mono c) ((hpart.1 k).trans (extend_at (mem_singleton_self a)))

theorem weighted_connected_step (hH : Admissible H) (hS : Sperner H)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {t : ℕ} (hn : ¬ CliqueMinor H (t+1))
    (hsize : t-1 < Fintype.card ι)
    {B : ι → Finset V} {g : ι → Fin 1} (hM : BoundaryModel H C B g)
    (hC : Connected H C) (hred : Reduced H C B) (hmarked : Marked H C B) :
    LocalProgress H C B g (id : ι → ι) (fun C I => Large C w I) := by
  classical
  obtain ⟨i,hi⟩ := free_slot hM hC (marked_touch hmarked) hn (by simpa using hsize)
  rcases joining_lemma hH hS hC (marksOf_family hmarked (g := g) 0)
      (marksOf_family hmarked (g := g) 0) with h | h | ⟨L,hL,R,hR,hJ⟩
  · exact weighted_free_step hH hS hw hM hi h
  · exact weighted_free_step hH hS hw hM hi h
  · obtain ⟨i,hi,_,rfl⟩ := mem_marksOf.mp hL
    obtain ⟨j,hj,_,rfl⟩ := mem_marksOf.mp hR
    exact weighted_join_step hw hM hred hi hj hJ

theorem weighted_sperner [Fintype V] (hH : Admissible H) (hS : Sperner H)
    {t : ℕ} (ht : 1 ≤ t) (hn : ¬ CliqueMinor H (t+1)) :
    WeightedTarget H t := by
  classical
  intro w hw
  let g : Fin t → Fin 1 := fun _ => 0
  let B : Fin t → Finset V := fun _ => ∅
  have hsize : t-1 < Fintype.card (Fin t) := by simp; omega
  obtain ⟨I,hp,hlarge⟩ := solve_recursion (H := H) hH
    (id : Fin t → Fin t) (fun C I => Large C w I)
    (large_empty w)
    (fun hd hX hY hGX hGY =>
      large_glue hGX hGY hd (fun c => hd.mono (hX c) (hY c)))
    (fun C B g hM i Y hm hY => weighted_trace_step hS hw hM i hm hY)
    (fun C B g hM hC hr hm => weighted_connected_step hH hS hw hn hsize hM hC hr hm)
    univ B g (model_empty univ g)
  exact ⟨I,fun i => compatible_independent hH (hp.2.1 i),hp.2.2,hlarge⟩

theorem weighted_bound [Fintype V] (hH : Admissible H)
    {t : ℕ} (ht : 1 ≤ t) (hn : ¬ CliqueMinor H (t+1)) :
    WeightedTarget H t := by
  classical
  have hA : Admissible (MinimalEdges H) := fun e he => hH e (minimalEdges_subset H he)
  have hn' : ¬ CliqueMinor (MinimalEdges H) (t+1) :=
    fun h => hn (minor_mono_edges (minimalEdges_subset H) h)
  intro w hw
  obtain ⟨S,hi,hd,hwt⟩ := weighted_sperner hA (minimalEdges_sperner H) ht hn' w hw
  exact ⟨S,fun i => independent_minimalEdges_iff.mp (hi i),hd,hwt⟩

end Steiner
