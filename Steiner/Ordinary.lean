module
public import Steiner.Parts
public import Steiner.Joining
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C : Finset V}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev PairColors (ι : Type*) := ι × Fin 2

def pairEmbed (i : ι) : Fin 2 ↪ PairColors ι :=
  ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩

theorem ordinary_trace_step (hS : Sperner H)
    {B : ι → Finset V} {g : ι → Fin 2} (hM : BoundaryModel H C B g)
    (i : ι) {W : Finset V} (hmin : MinimalTrace H (B i) C W)
    (hcard : 2 ≤ W.card) :
    LocalProgress H C B g (Prod.fst : PairColors ι → ι) Cover := by
  classical
  have hWC := trace_subset hmin.1
  have hW := trace_nonempty hmin.1
  obtain ⟨x,hx⟩ := hW
  have hBi := trace_owner_nonempty hmin.1
  have hind := trace_independent hS (hM.1 i) hmin.1
  let B' := Extend B {i} W
  let J := TwoParts W x
  let X := Assign (pairEmbed i) J
  have hpart := twoParts_partition hx
  have hC : ∀ j, Compatible H (B ((pairEmbed i j).1)) (J j) := by
    intro j
    exact compatible_of_minimal_trace (hM.1 i) hWC (twoParts_proper hx hcard j)
      (independent_mono hind (hpart.1 j)) hmin.2
  have hM' : BoundaryModel H (C \ W) B' g := by
    apply model_extend_of_connected hM hWC (fun _ _ => rfl)
    · intro a ha b hb _
      have ea := mem_singleton.mp ha
      have eb := mem_singleton.mp hb
      exact ea.trans eb.symm
    · intro a ha
      have ea := mem_singleton.mp ha
      subst a
      exact trace_absorb_connected (hM.2.1 i hBi) hmin.1
    · intro a ha hzero _ _ _
      have ea := mem_singleton.mp ha
      subst a
      simp [hzero] at hBi
  refine ⟨W,hWC,⟨x,hx⟩,B',g,X,hM',packing_assign (pairEmbed i) J hpart.1 hC hpart.2.2,
    cover_assign (pairEmbed i) J hpart.2.1,?_⟩
  have hinc := assign_owner_inclusion (B := B ∘ Prod.fst) (B' := B' ∘ Prod.fst)
    (pairEmbed i) J (fun c => extend_mono c.1)
    (fun j => (hpart.1 j).trans (extend_at (mem_singleton_self i)))
  exact hinc

theorem ordinary_free_step (hH : Admissible H) (hS : Sperner H)
    {B : ι → Finset V} {g : ι → Fin 2} (hM : BoundaryModel H C B g)
    {i : ι} (hfree : B i = ∅) {a : Fin 2}
    (hsmall : SmallHit H C (MarksOf H C B g a)) :
    LocalProgress H C B g (Prod.fst : PairColors ι → ι) Cover := by
  classical
  obtain ⟨W,hWC,hsmall,hHits⟩ := hsmall
  have hW := small_nonempty hH hsmall
  have hcW := small_connected hW hsmall
  obtain ⟨x,hx⟩ := hW
  let B' := Extend B {i} W
  let g' := Function.update g i a
  let J := TwoParts W x
  let X := Assign (pairEmbed i) J
  have hp := twoParts_partition hx
  have hcomp : ∀ j, Compatible H (B ((pairEmbed i j).1)) (J j) := by
    intro j
    change Compatible H (B i) (J j)
    rw [hfree]
    exact compatible_emptyOwner (twoParts_independent_small hH hS hx hsmall j)
  have hM' : BoundaryModel H (C \ W) B' g' := by
    apply model_extend hM hWC hcW
    · intro k hk
      have hki : k ≠ i := by
        intro he; subst k; simp [hfree] at hk
      simp [g',Function.update_of_ne hki]
    · intro k hk j hj _
      exact (mem_singleton.mp hk).trans (mem_singleton.mp hj).symm
    · intro j hj hjne
      have eq := mem_singleton.mp hj
      subst j
      simp [hfree] at hjne
    · intro j hj _ k hk hgroup
      have eq := mem_singleton.mp hj
      subst j
      have hki : k ≠ i := by
        intro eq; subst k; simp [hfree] at hk
      have hga : g k = a := by
        simp [g',Function.update_of_ne hki] at hgroup
        exact hgroup.symm
      exact touch_symm (marks_hit_touches hHits k hk hga)
  refine ⟨W,hWC,⟨x,hx⟩,B',g',X,hM',packing_assign (pairEmbed i) J hp.1 hcomp hp.2.2,
    cover_assign (pairEmbed i) J hp.2.1,?_⟩
  exact assign_owner_inclusion (B := B ∘ Prod.fst) (B' := B' ∘ Prod.fst)
    (pairEmbed i) J (fun c => extend_mono c.1)
    (fun j => (hp.1 j).trans (extend_at (mem_singleton_self i)))

def tripleEmbed (i j : ι) (hij : i ≠ j) : Fin 3 ↪ PairColors ι :=
  ⟨fun k => if k = 0 then (j,0) else if k = 1 then (i,0) else (i,1), by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [hij,hij.symm] at hab ⊢⟩

theorem ordinary_join_step {B : ι → Finset V} {g : ι → Fin 2}
    (_hH : Admissible H) (hM : BoundaryModel H C B g) (hred : Reduced H C B)
    {i j : ι} (hi : (B i).Nonempty) (hj : (B j).Nonempty)
    (hgi : g i = 0) (hgj : g j = 1)
    (hjoin : JoinWitness H C (Forbidden H (B i) C) (Forbidden H (B j) C)) :
    LocalProgress H C B g (Prod.fst : PairColors ι → ι) Cover := by
  classical
  have hij : i ≠ j := by
    intro h; subst j; rw [hgi] at hgj; exact (by decide : (0 : Fin 2) ≠ 1) hgj
  obtain ⟨W,hWC,hW,hL,hR,J,hpart,hind,hLI,hRI⟩ := hjoin
  let B' := Extend B {i,j} W
  let E := tripleEmbed i j hij
  let X := Assign E J
  have htI : Touch H (B i) W := by
    obtain ⟨x,hx⟩ := hL
    exact touch_of_forbidden_member (mem_inter.mp hx).2 (mem_inter.mp hx).1
  have htJ : Touch H (B j) W := by
    obtain ⟨x,hx⟩ := hR
    exact touch_of_forbidden_member (mem_inter.mp hx).2 (mem_inter.mp hx).1
  have hM' : BoundaryModel H (C \ W) B' g := by
    apply model_extend hM hWC hW (fun _ _ => rfl)
    · intro a ha b hb heq
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · rw [hgi,hgj] at heq; exact False.elim ((by decide : (0 : Fin 2) ≠ 1) heq)
      · rw [hgi,hgj] at heq; exact False.elim ((by decide : (1 : Fin 2) ≠ 0) heq)
      · rfl
    · intro a ha _
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact htI
      · exact htJ
    · intro a ha heq _ _ _
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp [heq] at hi
      · simp [heq] at hj
  have hav0 : Disjoint (J 0) (Forbidden H (B j) C) := by
    rw [disjoint_left]
    intro x hx hxR
    exact disjoint_left.mp hRI (mem_inter.mpr ⟨hpart.1 0 hx,hxR⟩) hx
  have havI (k : Fin 3) (hk : k ≠ 0) : Disjoint (J k) (Forbidden H (B i) C) := by
    rw [disjoint_left]
    intro x hx hxL
    exact disjoint_left.mp (hpart.2.2 k 0 hk) hx
      (hLI (mem_inter.mpr ⟨hpart.1 k hx,hxL⟩))
  have hcomp : ∀ k, Compatible H (B (E k).1) (J k) := by
    intro k
    by_cases hk : k = 0
    · subst k
      change Compatible H (B j) (J 0)
      exact compatible_of_singleton_traces ((hpart.1 0).trans hWC)
        (hM.1 j) (hind 0) (hred j) hav0
    · have heq : (E k).1 = i := by
        simp [E,tripleEmbed,hk]
        split <;> rfl
      rw [heq]
      exact compatible_of_singleton_traces ((hpart.1 k).trans hWC)
        (hM.1 i) (hind k) (hred i) (havI k hk)
  refine ⟨W,hWC,hW.1,B',g,X,hM',packing_assign E J hpart.1 hcomp hpart.2.2,
    cover_assign E J hpart.2.1,?_⟩
  apply assign_owner_inclusion (B := B ∘ Prod.fst) (B' := B' ∘ Prod.fst)
    E J (fun c => extend_mono c.1)
  intro k
  apply (hpart.1 k).trans
  apply extend_at
  change (E k).1 ∈ ({i,j} : Finset ι)
  fin_cases k <;> simp [E,tripleEmbed]

theorem ordinary_connected_step (hH : Admissible H) (hS : Sperner H)
    {t : ℕ} (hn : ¬ CliqueMinor H (t+1))
    (hsize : 2*(t-1) < Fintype.card ι)
    {B : ι → Finset V} {g : ι → Fin 2} (hM : BoundaryModel H C B g)
    (hC : Connected H C) (hred : Reduced H C B) (hmarked : Marked H C B) :
    LocalProgress H C B g (Prod.fst : PairColors ι → ι) Cover := by
  classical
  obtain ⟨i,hi⟩ := free_slot hM hC (marked_touch hmarked) hn (by simpa using hsize)
  rcases joining_lemma hH hS hC (marksOf_family hmarked (g := g) 0)
      (marksOf_family hmarked (g := g) 1) with h | h | ⟨L,hL,R,hR,hJ⟩
  · exact ordinary_free_step hH hS hM hi h
  · exact ordinary_free_step hH hS hM hi h
  · obtain ⟨i,hi,hgi,rfl⟩ := mem_marksOf.mp hL
    obtain ⟨j,hj,hgj,rfl⟩ := mem_marksOf.mp hR
    exact ordinary_join_step hH hM hred hi hj hgi hgj hJ

theorem proper_of_cover {K : Type*} [Fintype K] [DecidableEq K]
    [Fintype V] (hH : Admissible H) {I : K → Finset V}
    (hp : Packing H univ (fun _ => ∅) I) (hc : Cover univ I) :
    ∃ f : V → K, ∀ i e, e ∈ H → ∃ v ∈ e, f v ≠ i := by
  classical
  let f : V → K := fun v => Classical.choose (hc v (mem_univ v))
  have hf : ∀ v, v ∈ I (f v) := fun v => Classical.choose_spec (hc v (mem_univ v))
  refine ⟨f,?_⟩
  intro i e he
  by_contra hn
  push Not at hn
  apply compatible_independent hH (hp.2.1 i) e he
  intro v hv
  simpa [hn v hv] using hf v

theorem ordinary_sperner [Fintype V] (hH : Admissible H) (hS : Sperner H)
    {t : ℕ} (ht : 1 ≤ t) (hn : ¬ CliqueMinor H (t+1)) :
    OrdinaryTarget H t := by
  classical
  let ι := Fin (2*t-1)
  let g : ι → Fin 2 := fun _ => 0
  let B : ι → Finset V := fun _ => ∅
  have hsize : 2*(t-1) < Fintype.card ι := by
    simp [ι]; omega
  obtain ⟨I,hp,hc⟩ := solve_recursion (H := H) hH
    (Prod.fst : PairColors ι → ι) Cover
    (by intro x hx; simp at hx)
    (fun _ _ _ => cover_glue)
    (fun C B g hM i Y hm hY => ordinary_trace_step hS hM i hm hY)
    (fun C B g hM hC hr hm => ordinary_connected_step hH hS hn hsize hM hC hr hm)
    univ B g (model_empty univ g)
  obtain ⟨f,hf⟩ := proper_of_cover hH hp hc
  let e : PairColors ι ≃ Fin (4*t-2) := Fintype.equivFinOfCardEq (by
    simp [ι,PairColors]; omega)
  refine ⟨e ∘ f,?_⟩
  intro i E hE
  obtain ⟨v,hv,hne⟩ := hf (e.symm i) E hE
  exact ⟨v,hv,fun heq => hne (e.injective (heq.trans (e.apply_symm_apply i).symm))⟩

theorem ordinary_bound [Fintype V] (hH : Admissible H)
    {t : ℕ} (ht : 1 ≤ t) (hn : ¬ CliqueMinor H (t+1)) :
    OrdinaryTarget H t := by
  classical
  have hA : Admissible (MinimalEdges H) := fun e he => hH e (minimalEdges_subset H he)
  have hn' : ¬ CliqueMinor (MinimalEdges H) (t+1) :=
    fun h => hn (minor_mono_edges (minimalEdges_subset H) h)
  obtain ⟨f,hf⟩ := ordinary_sperner hA (minimalEdges_sperner H) ht hn'
  refine ⟨f,?_⟩
  intro i e he
  obtain ⟨e',he',hsub⟩ := exists_minimalEdge_below he
  obtain ⟨v,hv,hne⟩ := hf i e' he'
  exact ⟨v,hsub hv,hne⟩

end Steiner
