module

public import TetrominoDeposition.Cell.DisjointRegions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma region_pair (h : MarkedClocks α P N B) (A D : Tag → Set Time)
    (hd : ∀ p, Disjoint (A p) (D p)) :
    IndepFun (region A ∘ clocksOf N B) (region D ∘ clocksOf N B) P := by
  let S (e : Bool) := if e then A else D
  have hs : ∀ p, Pairwise fun i j => Disjoint (S i p) (S j p) := by
    intro p i j hij
    cases i <;> cases j <;> first | exact (hd p).symm | exact hd p | contradiction
  exact (regions_independent h hs).indepFun (show true ≠ false by decide)

def beforeCut (a : Tag → Time) (y : Observation → ℕ) : ClockField :=
  fun p t => y (p,0,min t (a p))

def afterCut (a : Tag → Time) (y : Observation → ℕ) : ClockField :=
  fun p t => y (p,a p,a p+t)

lemma restart_independent (h : MarkedClocks α P N B) (a : Tag → Time) :
    IndepFun (through a ∘ clocksOf N B) (restart a ∘ clocksOf N B) P := by
  let A := fun p => Iic (a p)
  let D := fun p => Ioi (a p)
  have hd : ∀ p, Disjoint (A p) (D p) := fun p =>
    Set.disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge h₁ h₂
  have ma : Measurable (beforeCut a) := by unfold beforeCut; fun_prop
  have md : Measurable (afterCut a) := by unfold afterCut; fun_prop
  refine ((region_pair h A D hd).comp ma md).congr ?_ ?_
  · filter_upwards [field_paths h] with ω hw
    funext p t
    have he : (0:Time) ≤ min t (a p) ∧ Ioc 0 (min t (a p)) ⊆ A p :=
      ⟨bot_le,fun _ h => h.2.trans (min_le_right _ _)⟩
    simp only [Function.comp_apply, beforeCut, region, ite_eq_left he, (hw p).1,
      Nat.sub_zero, through]
  · filter_upwards with ω
    funext p t
    have he : a p ≤ a p + t ∧ Ioc (a p) (a p+t) ⊆ D p :=
      ⟨le_self_add, fun _ h => h.1⟩
    simp only [Function.comp_apply, afterCut, region, ite_eq_left he, restart]

end TetrominoDeposition.Cell
