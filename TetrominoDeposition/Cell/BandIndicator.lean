/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ParentCopy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {F₀ : Ω → ℝ} {Y₀ : Ω × Ω → ℝ}

def secondHit (b : Bool) (m z q x : ℝ) :=
  if (1-2/q)*z < fromMedian b m x then (1:ℝ) else 0

def pickHalf (x : ℝ) := if 1/2 ≤ x then (1:ℝ) else 0

def parentMass (P : Measure Ω) (Y : Ω × Ω → ℝ) (b : Bool) (m z q : ℝ) (ω : Ω) :=
  ∫ ω', secondHit b m z q (Y (ω,ω')) ∂P

def parentFlag (P : Measure Ω) (Y : Ω × Ω → ℝ) (b : Bool) (m z q : ℝ) :=
  pickHalf ∘ parentMass P Y b m z q

lemma side_measurable (b : Bool) (m : ℝ) : Measurable (fromMedian b m) := by
  cases b <;> unfold fromMedian <;> simp <;> fun_prop

lemma pick_measurable : Measurable pickHalf :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

lemma second_measurable (b : Bool) (m z q : ℝ) : Measurable (secondHit b m z q) :=
  Measurable.ite (measurableSet_lt measurable_const (side_measurable b m))
    measurable_const measurable_const

lemma second_cost (hf : AEMeasurable F₀ P) (b : Bool) (m z q : ℝ) :
    Integrable (secondHit b m z q ∘ F₀) P ∧
    (∫ ω, secondHit b m z q (F₀ ω) ∂P) = sideMass P F₀ b m ((1-2/q)*z) := by
  let E := {ω | (1-2/q)*z < fromMedian b m (F₀ ω)}
  have he : NullMeasurableSet E P :=
    nullMeasurableSet_lt aemeasurable_const ((side_measurable b m).comp_aemeasurable hf)
  have hh : secondHit b m z q ∘ F₀ = E.indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp only [secondHit,E,Function.comp_apply,Set.indicator,mem_ofPred_eq]
  refine ⟨hh.symm ▸ (integrable_const _).indicator₀ he,?_⟩
  change (∫ ω, (secondHit b m z q ∘ F₀) ω ∂P) = P.real E
  rw [hh,integral_indicator₀ he,setIntegral_const,smul_eq_mul,mul_one]

end Chord

end TetrominoDeposition.Cell
