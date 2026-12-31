/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.WholeRow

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
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

def bundleRows (S : Set ℤ) (x : Catalogue) (a : S) := wholeRow a x

lemma bundle_meas (S : Set ℤ) : Measurable (bundleRows S) :=
  Measurable.of_eval fun i => whole_meas i

def divideRows (S : Set ℤ) (x : Catalogue) := (bundleRows Sᶜ x,bundleRows S x)

def unifyRows (S : Set ℤ) (p : (↥(Sᶜ) → FullRow) × (S → FullRow)) : Catalogue := by
  classical
  exact (fun i => if h : i ∈ S then (p.2 ⟨i,h⟩).1 else (p.1 ⟨i,h⟩).1,
    fun z => if h : z.1 ∈ S then (p.2 ⟨z.1,h⟩).2 z.2 else (p.1 ⟨z.1,h⟩).2 z.2)

lemma unify_meas (S : Set ℤ) : Measurable (unifyRows S) := by
  classical
  refine (Measurable.of_eval fun i => ?_).prodMk (Measurable.of_eval fun z => ?_)
  · by_cases hi : i ∈ S
    · simp only [dite_eq_left hi]
      exact measurable_snd.eval.fst
    simp only [dite_eq_right hi]
    exact measurable_fst.eval.fst
  by_cases hi : z.1 ∈ S
  · simp only [dite_eq_left hi]
    exact measurable_snd.eval.snd.eval
  simp only [dite_eq_right hi]
  exact measurable_fst.eval.snd.eval

lemma unify_divide (S : Set ℤ) : LeftInverse (unifyRows S) (divideRows S) := by
  intro x
  apply Prod.ext
  · funext i
    simp [unifyRows,divideRows,bundleRows,wholeRow]
  funext z
  simp [unifyRows,divideRows,bundleRows,wholeRow]

end Chord

end TetrominoDeposition.Cell
