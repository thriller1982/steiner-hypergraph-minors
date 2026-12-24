module
public import Steiner.Models
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
set_option linter.unusedSectionVars false
namespace Steiner
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]
variable {H : Hypergraph V} {C : Finset V}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Type*} [DecidableEq G]

def Active (B : ι → Finset V) : Finset ι :=
  univ.filter fun i => (B i).Nonempty

def GroupActive (B : ι → Finset V) (g : ι → G) (a : G) : Finset ι :=
  (Active B).filter fun i => g i = a

theorem mem_groupActive {B : ι → Finset V} {g : ι → G} {a : G} {i : ι} :
    i ∈ GroupActive B g a ↔ (B i).Nonempty ∧ g i = a := by
  simp [GroupActive,Active]

theorem clique_of_many_branches {B : ι → Finset V} {g : ι → G}
    (h : BoundaryModel H C B g) (hC : Connected H C)
    (htouch : ∀ i, (B i).Nonempty → Touch H (B i) C)
    {t : ℕ} {a : G} (hcard : t ≤ (GroupActive B g a).card) :
    CliqueMinor H (t+1) := by
  classical
  obtain ⟨S,hS,hcardS⟩ := exists_subset_card_eq hcard
  let e : Fin t ≃ S := (S.equivFinOfCardEq hcardS).symm
  let f : Fin t → ι := fun i => (e i).val
  have hf : Function.Injective f := fun i j heq =>
    e.injective (Subtype.ext heq)
  have hfg : ∀ i, (B (f i)).Nonempty ∧ g (f i) = a :=
    fun i => mem_groupActive.mp (hS (e i).property)
  let M : Fin (t+1) → Finset V := Fin.lastCases C fun i => B (f i)
  refine ⟨M,?_,?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [M] using hC
    · simpa [M] using h.2.1 (f j) (hfg j).1
  · intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hn; exact False.elim (hn rfl)
      · intro _
        simpa [M] using (h.1 (f j')).symm
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simpa [M] using h.1 (f i')
      · intro hij
        have hne : i' ≠ j' := fun eq => hij (congrArg Fin.castSucc eq)
        simpa [M] using h.2.2.1 (f i') (f j')
          (fun eq => hne (hf eq)) ((hfg i').2.trans (hfg j').2.symm)
  · intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hn; exact False.elim (hn rfl)
      · intro _
        simpa [M] using touch_symm (htouch (f j') (hfg j').1)
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simpa [M] using htouch (f i') (hfg i').1
      · intro hij
        have hne : i' ≠ j' := fun eq => hij (congrArg Fin.castSucc eq)
        simpa [M] using h.2.2.2 (f i') (f j') (fun eq => hne (hf eq))
          ((hfg i').2.trans (hfg j').2.symm) (hfg i').1 (hfg j').1

theorem group_card_lt {B : ι → Finset V} {g : ι → G} {t : ℕ}
    (h : BoundaryModel H C B g) (hC : Connected H C)
    (htouch : ∀ i, (B i).Nonempty → Touch H (B i) C)
    (hn : ¬ CliqueMinor H (t+1)) (a : G) :
    (GroupActive B g a).card < t :=
  lt_of_not_ge (fun hcard => hn (clique_of_many_branches h hC htouch hcard))

theorem free_slot {B : ι → Finset V} {g : ι → G} [Fintype G] {t : ℕ}
    (h : BoundaryModel H C B g) (hC : Connected H C)
    (htouch : ∀ i, (B i).Nonempty → Touch H (B i) C)
    (hn : ¬ CliqueMinor H (t+1))
    (hsize : Fintype.card G * (t-1) < Fintype.card ι) :
    ∃ i, B i = ∅ := by
  classical
  have hsum : (Active B).card = ∑ a : G, (GroupActive B g a).card := by
    exact card_eq_sum_card_fiberwise (fun i _ => mem_univ (g i))
  have hbound : (Active B).card ≤ Fintype.card G * (t-1) := by
    rw [hsum]
    calc
      _ ≤ ∑ _a : G, (t-1) := sum_le_sum fun a _ => by
        have := group_card_lt h hC htouch hn a
        omega
      _ = _ := by simp
  by_contra hnone
  push Not at hnone
  have eq : Active B = univ := by
    ext i
    simp [Active,hnone i]
  simp [eq] at hbound
  omega

end Steiner
