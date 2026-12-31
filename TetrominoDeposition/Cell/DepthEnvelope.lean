/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.DepthPeak

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

lemma peak_moment (h : Clocks P N) (side : EndFixed) (hb : 0 < b) (T : ℕ) :
    let f ω := Real.exp (peakDepth (N ω) side b T : ℝ)
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ b * Real.exp (24 * Real.exp 1 * T) := by
  obtain ⟨hi,he⟩ := peak_moment_aux h side b T
  let f := fun (j : ℕ) ω => Real.exp (scoreDepth (N ω) j (initialWindow T) side : ℝ)
  have hle (ω : Ω) : Real.exp (peakDepth (N ω) side b T : ℝ) ≤
      ∑ j ∈ Finset.range b, f j ω := by
    obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_eq_sup (Finset.range b)
      ⟨0,Finset.mem_range.mpr hb⟩ (fun j => scoreDepth (N ω) j (initialWindow T) side)
    rw [show peakDepth (N ω) side b T = _ from hj']
    exact Finset.single_le_sum (f:=fun j => f j ω) (fun _ _ => (Real.exp_pos _).le) hj
  have ih := hi.mono' (Real.measurable_exp.comp_aemeasurable
    ((show Measurable (fun k : ℕ => (k : ℝ)) from measurable_of_countable _).comp_aemeasurable (peak_meas h side b T))).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [comp_apply,Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle ω)
  exact ⟨ih,(integral_mono ih hi hle).trans he⟩

def peakRatio (n : Counts) (side : EndFixed) (b T : ℕ) : ℝ :=
  4 * (peakDepth n side b T : ℝ) / T

lemma peakRatio_nonneg (n : Counts) (side : EndFixed) (b T : ℕ) :
    0 ≤ peakRatio n side b T := by unfold peakRatio; positivity

end TetrominoDeposition.Cell
