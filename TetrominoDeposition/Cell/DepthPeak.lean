/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.SitePeak
public import TetrominoDeposition.Cell.WindowClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

lemma depth_peak_le (n : Counts) (side : EndFixed) {j : ℕ} (hj : j < b) (T : ℕ) :
    scoreDepth n j (initialWindow T) side ≤ peakDepth n side b T :=
  Finset.le_sup (f:=fun i : ℕ => scoreDepth n i (initialWindow T) side)
    (Finset.mem_range.mpr hj)

lemma peak_meas (h : Clocks P N) (side : EndFixed) (b T : ℕ) :
    AEMeasurable (fun ω => peakDepth (N ω) side b T) P :=
  (measurable_natPeak b).comp_aemeasurable (aemeasurable_pi_iff.mpr fun j =>
    (full_depth h j (initialWindow T) side).2.1)

lemma peak_moment_aux (h : Clocks P N) (side : EndFixed) (b T : ℕ) :
    let F := fun ω => ∑ j ∈ Finset.range b,
      Real.exp (scoreDepth (N ω) j (initialWindow T) side : ℝ)
    Integrable F P ∧ (∫ ω, F ω ∂P) ≤ b * Real.exp (24 * Real.exp 1 * T) := by
  let f := fun (j : ℕ) ω => Real.exp (scoreDepth (N ω) j (initialWindow T) side : ℝ)
  have hh (j : ℕ) : Integrable (f j) P ∧
      (∫ ω, f j ω ∂P) ≤ Real.exp (24 * Real.exp 1 * T) := by
    simpa only [f,scoreDepth,initialWindow,NNReal.coe_natCast,NNReal.coe_zero,
      sub_zero,one_mul,←mul_assoc,mul_comm (Real.exp 1) (24 : ℝ)]
      using (full_depth h j (initialWindow T) side).2.2.2.2 1
  refine ⟨integrable_finsetSum _ (fun j _ => (hh j).1),?_⟩
  rw [integral_finsetSum _ (fun j _ => (hh j).1)]
  simpa using Finset.sum_le_sum (s:=Finset.range b) (fun j _ => (hh j).2)

end TetrominoDeposition.Cell
