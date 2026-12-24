module
public import Steiner.Connectivity

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C : Finset V}

def Hits (T : Finset V) (F : Finset (Finset V)) : Prop :=
  ∀ L ∈ F, (T ∩ L).Nonempty

def MarkFamily (C : Finset V) (F : Finset (Finset V)) : Prop :=
  ∀ L ∈ F, L.Nonempty ∧ L ⊆ C

def SmallHit (H : Hypergraph V) (C : Finset V) (F : Finset (Finset V)) : Prop :=
  ∃ W ⊆ C, (W.card = 1 ∨ W ∈ H) ∧ Hits W F

theorem hits_mono {T U : Finset V} {F : Finset (Finset V)}
    (h : Hits T F) (htu : T ⊆ U) : Hits U F := by
  intro L hl
  obtain ⟨x,hx⟩ := h L hl
  exact ⟨x, mem_inter.mpr ⟨htu (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩

theorem hits_all {F : Finset (Finset V)} (hF : MarkFamily C F) : Hits C F := by
  intro L hl
  obtain ⟨⟨x,hx⟩,hs⟩ := hF L hl
  exact ⟨x, mem_inter.mpr ⟨hs hx,hx⟩⟩

/-- Starting with a connected region that has not hit both mark families,
one can stop at the edge which first makes the union hit both. -/
theorem first_hit_step {F G : Finset (Finset V)}
    (hC : Connected H C) (hF : MarkFamily C F) (hG : MarkFamily C G)
    {U : Finset V} (hu : Connected H U) (huC : U ⊆ C)
    (hnot : ¬ (Hits U F ∧ Hits U G)) :
    ∃ P ⊆ C, ∃ e ∈ H, e ⊆ C ∧ Connected H P ∧ Connected H (P ∪ e) ∧
      ¬ (Hits P F ∧ Hits P G) ∧ Hits (P ∪ e) F ∧ Hits (P ∪ e) G := by
  classical
  induction n : C.card - U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    have hne : U ≠ C := by
      intro heq
      subst U
      exact hnot ⟨hits_all hF,hits_all hG⟩
    have hlt : U ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨huC,hne⟩
    obtain ⟨e,he,heC,hmeet,hnew⟩ := grow_connected hC hlt hu.1
    have heNon : e.Nonempty := by
      obtain ⟨x,hx⟩ := hmeet
      exact ⟨x,(mem_inter.mp hx).1⟩
    have hUe : Connected H (U ∪ e) :=
      connected_union_overlap hu (connected_edge he heNon)
        (by simpa [inter_comm] using hmeet)
    have hUeC : U ∪ e ⊆ C := union_subset huC heC
    by_cases hhit : Hits (U ∪ e) F ∧ Hits (U ∪ e) G
    · exact ⟨U,huC,e,he,heC,hu,hUe,hnot,hhit.1,hhit.2⟩
    · have hss : U ⊂ U ∪ e := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨subset_union_left, ?_⟩
        intro heq
        apply hnew
        rw [heq]
        exact subset_union_right
      have hcard := card_lt_card hss
      have hcard' := card_le_card hUeC
      exact ih (C.card - (U ∪ e).card) (by omega) hUe hUeC hhit rfl

/-- If neither family is hit by one singleton or edge, a connected
subregion meets two marks whose traces in it are disjoint. -/
theorem separate_marks {F G : Finset (Finset V)}
    (hC : Connected H C) (hF : MarkFamily C F) (hG : MarkFamily C G)
    (hnF : ¬ SmallHit H C F) (hnG : ¬ SmallHit H C G) :
    ∃ T ⊆ C, Connected H T ∧ ∃ L ∈ F, ∃ R ∈ G,
      (T ∩ L).Nonempty ∧ (T ∩ R).Nonempty ∧ Disjoint (T ∩ L) (T ∩ R) := by
  classical
  obtain ⟨x,hx⟩ := hC.1
  have hxC : ({x} : Finset V) ⊆ C := singleton_subset_iff.mpr hx
  have hn : ¬ (Hits ({x} : Finset V) F ∧ Hits ({x} : Finset V) G) := by
    intro h
    exact hnF ⟨{x},hxC,Or.inl (card_singleton x),h.1⟩
  obtain ⟨P,hPC,e,he,heC,hP,hT,hnot,hTF,hTG⟩ :=
    first_hit_step hC hF hG (connected_singleton H x) hxC hn
  have heF : ¬ Hits e F := fun h => hnF ⟨e,heC,Or.inr he,h⟩
  have heG : ¬ Hits e G := fun h => hnG ⟨e,heC,Or.inr he,h⟩
  by_cases hpF : Hits P F
  · have hpG : ¬ Hits P G := fun h => hnot ⟨hpF,h⟩
    unfold Hits at hpG heF
    push Not at hpG heF
    obtain ⟨R,hRG,hPR⟩ := hpG
    obtain ⟨L,hLF,heL⟩ := heF
    refine ⟨P ∪ e,union_subset hPC heC,hT,L,hLF,R,hRG,hTF L hLF,hTG R hRG,?_⟩
    rw [disjoint_left]
    intro y hyL hyR
    have hyT := (mem_inter.mp hyL).1
    have hyL' := (mem_inter.mp hyL).2
    have hyR' := (mem_inter.mp hyR).2
    rcases mem_union.mp hyT with hyP | hye
    · exact not_nonempty_empty (hPR ▸ (⟨y,mem_inter.mpr ⟨hyP,hyR'⟩⟩ : (P ∩ R).Nonempty))
    · exact not_nonempty_empty (heL ▸ (⟨y,mem_inter.mpr ⟨hye,hyL'⟩⟩ : (e ∩ L).Nonempty))
  · unfold Hits at hpF heG
    push Not at hpF heG
    obtain ⟨L,hLF,hPL⟩ := hpF
    obtain ⟨R,hRG,heR⟩ := heG
    refine ⟨P ∪ e,union_subset hPC heC,hT,L,hLF,R,hRG,hTF L hLF,hTG R hRG,?_⟩
    rw [disjoint_left]
    intro y hyL hyR
    have hyT := (mem_inter.mp hyL).1
    have hyL' := (mem_inter.mp hyL).2
    have hyR' := (mem_inter.mp hyR).2
    rcases mem_union.mp hyT with hyP | hye
    · exact not_nonempty_empty (hPL ▸ (⟨y,mem_inter.mpr ⟨hyP,hyL'⟩⟩ : (P ∩ L).Nonempty))
    · exact not_nonempty_empty (heR ▸ (⟨y,mem_inter.mpr ⟨hye,hyR'⟩⟩ : (e ∩ R).Nonempty))

end Steiner
