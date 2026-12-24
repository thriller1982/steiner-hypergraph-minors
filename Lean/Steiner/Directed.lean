module
public import Steiner.Main
public import Mathlib.Logic.Relation

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
open scoped BigOperators
open Relation
variable {V : Type*} [DecidableEq V] [Fintype V]

abbrev Digraph (V : Type*) := V → V → Prop

def InducedArc (D : Digraph V) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ D x y

def Reach (D : Digraph V) (S : Finset V) := ReflTransGen (InducedArc D S)

def StrongSet (D : Digraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, Reach D S x y

def Acyclic (D : Digraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ¬ TransGen (InducedArc D S) x x

def ArcsBoth (D : Digraph V) (A B : Finset V) : Prop :=
  (∃ x ∈ A, ∃ y ∈ B, D x y) ∧ (∃ x ∈ B, ∃ y ∈ A, D x y)

def StrongCliqueMinor (D : Digraph V) (s : ℕ) : Prop :=
  ∃ B : Fin s → Finset V,
    (∀ i, StrongSet D (B i)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ArcsBoth D (B i) (B j))

/-- We use all strongly connected vertex sets of size at least two
instead of only cycle vertex sets. The next equivalence proves that
this alternative hypergraph has exactly the required independent sets. -/
noncomputable def StrongHypergraph (D : Digraph V) : Hypergraph V :=
  by classical exact (univ : Finset V).powerset.filter fun S => 2 ≤ S.card ∧ StrongSet D S

theorem mem_strongHypergraph {D : Digraph V} {S : Finset V} :
    S ∈ StrongHypergraph D ↔ 2 ≤ S.card ∧ StrongSet D S := by
  classical
  simp [StrongHypergraph]

theorem strongHypergraph_admissible (D : Digraph V) : Admissible (StrongHypergraph D) :=
  fun _ h => (mem_strongHypergraph.mp h).1

theorem reach_mono {D : Digraph V} {A B : Finset V} (hab : A ⊆ B)
    {x y : V} (h : Reach D A x y) : Reach D B x y :=
  ReflTransGen.mono (r := InducedArc D A) (p := InducedArc D B)
    (fun _ _ h => ⟨hab h.1,hab h.2.1,h.2.2⟩) x y h

noncomputable def Scc (D : Digraph V) (S : Finset V) (x : V) : Finset V :=
  by classical exact S.filter fun y => Reach D S x y ∧ Reach D S y x

theorem mem_scc {D : Digraph V} {S : Finset V} {x y : V} :
    y ∈ Scc D S x ↔ y ∈ S ∧ Reach D S x y ∧ Reach D S y x := by
  classical
  simp [Scc]

theorem reach_scc {D : Digraph V} {S : Finset V} {x a b : V}
    (hxa : Reach D S x a) (hbx : Reach D S b x)
    (h : Reach D S a b) : Reach D (Scc D S x) a b := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail hpre hedge ih =>
    have hback := (ReflTransGen.single hedge).trans hbx
    have hfrom := hxa.trans hpre
    have ha := mem_scc.mpr ⟨hedge.1,hfrom,hback⟩
    have hb := mem_scc.mpr ⟨hedge.2.1,hfrom.tail hedge,hbx⟩
    exact (ih hback).tail ⟨ha,hb,hedge.2.2⟩

theorem scc_strong {D : Digraph V} {S : Finset V} {x : V} (hx : x ∈ S) :
    StrongSet D (Scc D S x) := by
  refine ⟨⟨x,mem_scc.mpr ⟨hx,ReflTransGen.refl,ReflTransGen.refl⟩⟩,?_⟩
  intro a ha b hb
  obtain ⟨_,hxa,hax⟩ := mem_scc.mp ha
  obtain ⟨_,hxb,hbx⟩ := mem_scc.mp hb
  exact reach_scc hxa hbx (hax.trans hxb)

theorem trans_first {α : Type*} {r : α → α → Prop} {a b : α}
    (h : TransGen r a b) : ∃ y, r a y ∧ ReflTransGen r y b := by
  induction h with
  | single h => exact ⟨_,h,ReflTransGen.refl⟩
  | tail _ h ih =>
    obtain ⟨y,hay,hy⟩ := ih
    exact ⟨y,hay,hy.tail h⟩

theorem reach_to_trans_of_ne {α : Type*} {r : α → α → Prop} {a b : α}
    (h : ReflTransGen r a b) (hne : a ≠ b) : TransGen r a b := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | tail hpre hlast =>
    exact TransGen.tail' hpre hlast

theorem independent_iff_acyclic {D : Digraph V} (hloop : ∀ x, ¬ D x x)
    {S : Finset V} : Independent (StrongHypergraph D) S ↔ Acyclic D S := by
  classical
  constructor
  · intro hi x hx hcycle
    obtain ⟨y,hxy,hyx⟩ := trans_first hcycle
    have hne : x ≠ y := by
      intro he; subst y; exact hloop x hxy.2.2
    let T := Scc D S x
    have hxT : x ∈ T := mem_scc.mpr ⟨hx,ReflTransGen.refl,ReflTransGen.refl⟩
    have hyT : y ∈ T := mem_scc.mpr ⟨hxy.2.1,ReflTransGen.single hxy,hyx⟩
    have hcard : 2 ≤ T.card := by
      have hsub : ({x,y} : Finset V) ⊆ T := by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxT
        · exact hyT
      have hh := card_le_card hsub
      simpa [hne] using hh
    exact hi T (mem_strongHypergraph.mpr ⟨hcard,scc_strong hx⟩)
      (fun z hz => (mem_scc.mp hz).1)
  · intro ha e he hes
    obtain ⟨hcard,hstrong⟩ := mem_strongHypergraph.mp he
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (by omega : 1 < e.card)
    have hxy := reach_mono hes (hstrong.2 x hx y hy)
    have hyx := reach_mono hes (hstrong.2 y hy x hx)
    exact ha x (hes hx) ((reach_to_trans_of_ne hxy hne).trans (reach_to_trans_of_ne hyx hne.symm))

theorem hyper_connected_strong {D : Digraph V} {S : Finset V}
    (h : Connected (StrongHypergraph D) S) : StrongSet D S := by
  classical
  refine ⟨h.1,?_⟩
  intro x hx y hy
  let U := S.filter fun v => Reach D S x v
  by_contra hn
  have hxU : x ∈ U := mem_filter.mpr ⟨hx,ReflTransGen.refl⟩
  have hyN : y ∈ S \ U := mem_sdiff.mpr ⟨hy,fun h => hn (mem_filter.mp h).2⟩
  obtain ⟨e,he,hes,⟨a,ha⟩,⟨b,hb⟩⟩ :=
    h.2 U (filter_subset _ _) ⟨x,hxU⟩ ⟨y,hyN⟩
  have hstrong := (mem_strongHypergraph.mp he).2
  have hab := reach_mono hes (hstrong.2 a (mem_inter.mp ha).1 b (mem_inter.mp hb).1)
  have hxb := ((mem_filter.mp (mem_inter.mp ha).2).2).trans hab
  exact (mem_sdiff.mp (mem_inter.mp hb).2).2 (mem_filter.mpr ⟨hes (mem_inter.mp hb).1,hxb⟩)

theorem cross_arc_of_reach {D : Digraph V} {A B : Finset V}
    (hd : Disjoint A B) {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (h : Reach D (A ∪ B) x y) :
    ∃ a ∈ A, ∃ b ∈ B, D a b := by
  classical
  by_contra hn
  push Not at hn
  have hstay : y ∈ A := by
    clear hy
    induction h with
    | refl => exact hx
    | tail _ he ih =>
      rcases mem_union.mp he.2.1 with hA | hB
      · exact hA
      · exact False.elim (hn _ ih _ hB he.2.2)
  exact disjoint_left.mp hd hstay hy

theorem hyper_touch_arcs {D : Digraph V} {A B : Finset V}
    (hd : Disjoint A B) (h : Touch (StrongHypergraph D) A B) : ArcsBoth D A B := by
  obtain ⟨e,he,hes,⟨x,hx⟩,⟨y,hy⟩⟩ := h
  have hstrong := (mem_strongHypergraph.mp he).2
  refine ⟨cross_arc_of_reach hd (mem_inter.mp hx).2 (mem_inter.mp hy).2
    (reach_mono hes (hstrong.2 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)),?_⟩
  apply cross_arc_of_reach hd.symm (mem_inter.mp hy).2 (mem_inter.mp hx).2
  have hsub : e ⊆ B ∪ A := by simpa [union_comm] using hes
  exact reach_mono hsub (hstrong.2 y (mem_inter.mp hy).1 x (mem_inter.mp hx).1)

theorem hyper_minor_strong_minor {D : Digraph V} {s : ℕ}
    (h : CliqueMinor (StrongHypergraph D) s) : StrongCliqueMinor D s := by
  obtain ⟨B,hc,hd,ht⟩ := h
  exact ⟨B,fun i => hyper_connected_strong (hc i),hd,
    fun i j hij => hyper_touch_arcs (hd i j hij) (ht i j hij)⟩

/-- Directed consequence in the manuscript: loopless finite digraphs
excluding a bidirected complete strong minor have both bounds. -/
theorem directed_main (D : Digraph V) (hloop : ∀ x, ¬ D x x)
    (t : ℕ) (ht : 1 ≤ t) (hn : ¬ StrongCliqueMinor D (t+1)) :
    (∃ f : V → Fin (4*t-2), ∀ i, Acyclic D (univ.filter fun v => f v = i)) ∧
    (∃ a : Finset V → ℝ,
      (∀ S, 0 ≤ a S) ∧ (∀ S, ¬ Acyclic D S → a S = 0) ∧
      (∀ v, 1 ≤ ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ S), a S) ∧
      (∑ S ∈ (univ : Finset V).powerset, a S) ≤ 3*t) := by
  classical
  have hminor : ¬ CliqueMinor (StrongHypergraph D) (t+1) :=
    fun h => hn (hyper_minor_strong_minor h)
  obtain ⟨f,hf⟩ := ordinary_bound (strongHypergraph_admissible D) ht hminor
  obtain ⟨a,ha,haz,hcov,hsum⟩ := fractional_bound (strongHypergraph_admissible D) ht hminor
  refine ⟨⟨f,?_⟩,⟨a,ha,?_,hcov,hsum⟩⟩
  · intro i
    apply (independent_iff_acyclic hloop).mp
    intro e he hes
    obtain ⟨v,hv,hne⟩ := hf i e he
    exact hne (mem_filter.mp (hes hv)).2
  · intro S hs
    exact haz S (fun h => hs ((independent_iff_acyclic hloop).mp h))

end Steiner
