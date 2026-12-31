/-
Le Chen. Integer prices and moments of flat spatial differences. Book, Chapters 13 and 15. For the
underlying price comparison, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.DifferencePowers
public import TetrominoDeposition.Cell.LatticeKernel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {y : ℤ} {t : Time} {B : Bits} {k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma remainder_average (h : MarkedClocks α P N M) (t : Time) (y a : ℤ) :
    let X := diffScore N M t y 0
    let R := fun ω => remainderAt a (X ω)
    Integrable R P ∧ (∫ ω, R ω ∂P) = hinge P N M t y 0 a - max (-(a:ℝ)) 0 := by
  let X := diffScore N M t y 0
  obtain ⟨hi,he⟩ := diff_mean h t y 0
  have hj : Integrable (fun ω => max (X ω - a) 0) P :=
    (hi.sub (integrable_const (a:ℝ))).pos_part
  have hc : Integrable (fun _ : Ω => max (-(a:ℝ)) 0) P := integrable_const _
  have hd : Integrable (fun ω => if a < 0 then X ω else 0) P := by
    by_cases ha : a < 0
    · simp only [ite_eq_left ha]; exact hi
    · simp only [ite_eq_right ha]
      exact integrable_const _
  have hz : (∫ ω, (if a < 0 then X ω else 0) ∂P) = 0 := by
    by_cases ha : a < 0
    · simp only [ite_eq_left ha]; exact he
    · simp [ha]
  refine ⟨(hj.sub hc).sub hd,?_⟩
  simp only [remainderAt]
  have hp : Integrable (fun ω => max (X ω - a) 0 - max (-(a:ℝ)) 0) P := hj.sub hc
  rw [integral_sub hp hd,integral_sub hj hc,hz,sub_zero,integral_const,
    probReal_univ,one_smul]
  rfl

end Competition

end TetrominoDeposition.Cell
