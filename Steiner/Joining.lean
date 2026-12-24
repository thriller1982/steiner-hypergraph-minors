module
public import Steiner.ChainLayers

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C L R : Finset V}
variable {l : List (Finset V)}

theorem finalLayer_independent (_hH : Admissible H) (hS : Sperner H)
    (h : ShortestChain H C L R l) (hlen : 0 < l.length) (i : ℕ) :
    Independent H ((edgeUnion l).filter fun x => finalLayer L R l x = i) := by
  classical
  by_cases hi : i = 0
  · subst i
    have hsub : ((edgeUnion l).filter fun x => finalLayer L R l x = 0) ⊆
        chainNode L R l 1 := by
      intro x hx
      exact finalLayer_left_subset h (mem_filter.mp hx).1 (mem_filter.mp hx).2
    have hne : ((edgeUnion l).filter fun x => finalLayer L R l x = 0) ≠
        chainNode L R l 1 := by
      obtain ⟨x,hx⟩ := node_overlap_next h.1 (i := 1) (by omega)
      have hd := node_nonadjacent_disjoint h (i := 0) (j := 2) (by omega) (by omega)
      intro heq
      have hx' : x ∈ (edgeUnion l).filter fun x => finalLayer L R l x = 0 :=
        heq ▸ (mem_inter.mp hx).1
      have hx0 := finalLayer_mem (L := L) (R := R) (mem_filter.mp hx').1
      rw [(mem_filter.mp hx').2] at hx0
      exact disjoint_left.mp hd hx0 (mem_inter.mp hx).2
    exact independent_proper_edge hS (node_internal_edge h.1 (by omega) (by omega))
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
  · let m := min i l.length
    have hm : 0 < m := by dsimp [m]; omega
    have hmi : m ≤ i := min_le_left _ _
    have hml : m ≤ l.length := min_le_right _ _
    have hsub : ((edgeUnion l).filter fun x => finalLayer L R l x = i) ⊆
        chainNode L R l m := by
      intro x hx
      exact finalLayer_positive_subset h (mem_filter.mp hx).1 (by omega) (mem_filter.mp hx).2
    have hne : ((edgeUnion l).filter fun x => finalLayer L R l x = i) ≠
        chainNode L R l m := by
      obtain ⟨x,hx⟩ := node_overlap_next h.1 (i := m-1) (by omega)
      have hxm : x ∈ chainNode L R l m := by
        simpa [show m-1+1=m by omega] using (mem_inter.mp hx).2
      have hxW := node_internal_subset h.1 hm hml hxm
      have hxl := firstLayer_le_of_mem (i := m-1) (by omega) (mem_inter.mp hx).1
      have hxeq := finalLayer_eq_first_of_lt h hxW (by omega)
      intro heq
      have hx' : x ∈ (edgeUnion l).filter fun x => finalLayer L R l x = i :=
        heq ▸ hxm
      have hxi := (mem_filter.mp hx').2
      omega
    exact independent_proper_edge hS (node_internal_edge h.1 hm hml)
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)

theorem shortest_chain_join (hH : Admissible H) (hS : Sperner H)
    (h : ShortestChain H C L R l) (hne : l ≠ []) (hLR : Disjoint L R) :
    JoinWitness H C L R := by
  classical
  let W := edgeUnion l
  have hlen : 0 < l.length := List.length_pos_iff.mpr hne
  have hWC : W ⊆ C := edgeUnion_subset fun e he => (h.1.1 e he).2
  have hW : Connected H W := edgeUnion_connected hH hne
    (fun e he => (h.1.1 e he).1) h.1.2.tail.left_of_append
  have hL : (W ∩ L).Nonempty := by
    obtain ⟨x,hx⟩ := node_overlap_next h.1 (i := 0) (by omega)
    exact ⟨x, mem_inter.mpr ⟨node_internal_subset h.1 (by omega) (by omega) (mem_inter.mp hx).2,
      by simpa [node_zero] using (mem_inter.mp hx).1⟩⟩
  have hR : (W ∩ R).Nonempty := by
    obtain ⟨x,hx⟩ := node_overlap_next h.1 (i := l.length) (by omega)
    exact ⟨x, mem_inter.mpr ⟨node_internal_subset h.1 hlen le_rfl (mem_inter.mp hx).1,
      by simpa [node_final] using (mem_inter.mp hx).2⟩⟩
  apply join_of_layers hH hWC hW hL hR (finalLayer L R l)
    (finalLayer_independent hH hS h hlen)
  · intro e he heW x hx y hy
    by_contra hn
    have hxy : finalLayer L R l y + 2 < finalLayer L R l x := by omega
    apply node_edge_span h hxy (finalLayer_bound (heW hx)) he (heW.trans hWC)
    · exact ⟨y,mem_inter.mpr ⟨finalLayer_mem (heW hy),hy⟩⟩
    · exact ⟨x,mem_inter.mpr ⟨hx,finalLayer_mem (heW hx)⟩⟩
  · intro x hx
    have hxL := (mem_inter.mp hx).2
    have hnR : x ∉ R := fun hr => disjoint_left.mp hLR hxL hr
    simp [finalLayer,hnR,firstLayer_zero hxL]
  · intro x hx
    have hxR := (mem_inter.mp hx).2
    have he := firstLayer_end h (mem_inter.mp hx).1 hxR
    unfold finalLayer
    split
    · rename_i hmod
      omega
    · rename_i hn
      simp only [hxR,true_and] at hn
      simpa [he] using hn

theorem joining_lemma (hH : Admissible H) (hS : Sperner H)
    {F G : Finset (Finset V)} (hC : Connected H C)
    (hF : MarkFamily C F) (hG : MarkFamily C G) :
    SmallHit H C F ∨ SmallHit H C G ∨
      ∃ L ∈ F, ∃ R ∈ G, JoinWitness H C L R := by
  classical
  by_cases hf : SmallHit H C F
  · exact Or.inl hf
  by_cases hg : SmallHit H C G
  · exact Or.inr (Or.inl hg)
  obtain ⟨T,hTC,hT,L,hLF,R,hRG,hTL,hTR,hdis⟩ := separate_marks hC hF hG hf hg
  have hTL' : (T ∩ (T ∩ L)).Nonempty := by simpa [inter_assoc] using hTL
  have hTR' : (T ∩ (T ∩ R)).Nonempty := by simpa [inter_assoc] using hTR
  obtain ⟨l,hl⟩ := exists_shortest_chain hT hTL' hTR'
  have hn : l ≠ [] := by
    intro heq
    subst l
    have hover : Overlap (T ∩ L) (T ∩ R) := by
      exact List.isChain_pair.mp hl.1.2
    exact (not_disjoint_iff_nonempty_inter.mpr hover) hdis
  obtain ⟨W,hWT,hW,hWL,hWR,I,hpart,hind,hLI,hRI⟩ :=
    shortest_chain_join hH hS hl hn hdis
  have hL : W ∩ (T ∩ L) = W ∩ L := by
    ext x; simp only [mem_inter]; constructor
    · rintro ⟨h1,_,h2⟩; exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩; exact ⟨h1,hWT h1,h2⟩
  have hR : W ∩ (T ∩ R) = W ∩ R := by
    ext x; simp only [mem_inter]; constructor
    · rintro ⟨h1,_,h2⟩; exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩; exact ⟨h1,hWT h1,h2⟩
  rw [hL] at hWL hLI
  rw [hR] at hWR hRI
  exact Or.inr (Or.inr ⟨L,hLF,R,hRG,W,hWT.trans hTC,hW,hWL,hWR,I,hpart,hind,hLI,hRI⟩)

end Steiner
