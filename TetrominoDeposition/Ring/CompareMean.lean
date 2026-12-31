/-
Le Chen. The squared deviation at any deterministic centre. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.FlagAverage
public import TetrominoDeposition.Ring.CountMedian

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {X : Ω → ℕ → ℝ} {n : ℕ}

lemma compare_center (hn : HasLaw N (poissonMeasure n) P) (hi : IndepFun N X P)
    (hm : ∀ᵐ ω ∂P, Monotone (X ω)) (hx : MemLp (fun ω => X ω n) 2 P)
    (hz : MemLp (fun ω => X ω (N ω)) 2 P) (b : ℝ) :
    (∫ ω, (X ω n - b)^2 ∂P) ≤ 2 * ∫ ω, (X ω (N ω) - b)^2 ∂P := by
  let Y (ω : Ω) := X ω n - b
  have hy : MemLp Y 2 P := hx.sub (memLp_const b)
  have iy : IndepFun N Y P := hi.comp measurable_id ((measurable_pi_apply n).sub measurable_const)
  have ineg : IndepFun N (fun ω => -Y ω) P := iy.comp measurable_id measurable_neg
  obtain ⟨hp,hq⟩ := count_median hn
  obtain ⟨iu,hu⟩ := flag_mean (D := Ici n) hn.aemeasurable hp iy hy
  obtain ⟨iv,hv⟩ := flag_mean (D := Iic n) hn.aemeasurable hq ineg hy.neg
  have hx' : (∫ ω, (Y ω)^2 ∂P) =
      (∫ ω, above (Y ω) ∂P) + ∫ ω, above (-Y ω) ∂P := by
    rw [← integral_add (above_integrable hy) (above_integrable (Y := fun ω => -Y ω) hy.neg)]
    exact integral_congr_ae (Eventually.of_forall fun _ => (above_add _).symm)
  have hz' := (hz.sub (memLp_const b)).integrable_sq
  have ht : (∫ ω, flag (Ici n) (N ω) * above (Y ω) ∂P) +
      (∫ ω, flag (Iic n) (N ω) * above (-Y ω) ∂P) ≤
      ∫ ω, (X ω (N ω) - b)^2 ∂P := by
    rw [← integral_add iu iv]
    refine integral_mono_ae (iu.add iv) hz' ?_
    filter_upwards [hm] with ω hω using compare_square hω n (N ω) b
  change (∫ ω, (Y ω)^2 ∂P) ≤ _
  linarith only [hx',hu,hv,ht]

end TetrominoDeposition.Ring
