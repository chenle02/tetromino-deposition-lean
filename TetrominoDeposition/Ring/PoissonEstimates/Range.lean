/-
Le Chen. The oscillation controls the width and the mean input range. Book P:rc-poisson,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairWidth.Closure
public import TetrominoDeposition.Ring.Extremes
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.PoissonEstimates

lemma width_upper {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → Surface L} {C : ℝ} (hs : Statistics P H)
    (hm : MemLp (fun ω => peak (H ω) - low (H ω)) 2 P)
    (hb : lpNorm (fun ω => peak (H ω) - low (H ω)) 2 P ≤ C) :
    (∫ ω, widthSq (H ω) ∂P) ≤ C^2 := by
  let X := fun ω => peak (H ω) - low (H ω)
  change MemLp X 2 P at hm
  have he : Real.sqrt (∫ ω, X ω ^ 2 ∂P) = lpNorm X 2 P := by
    rw [Real.sqrt_eq_rpow,
      lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        hm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs,one_div]
  calc
    _ ≤ ∫ ω, X ω ^ 2 ∂P := by
      refine integral_mono hs.2.2.2.2.1 hm.integrable_sq fun ω => ?_
      refine (width_le_halfRange (H ω)).trans (pow_le_pow_left₀ (halfRange_nonneg _) ?_ 2)
      exact half_le_self (sub_nonneg.mpr ((low_le (H ω) 0).trans (le_peak (H ω) 0)))
    _ ≤ C^2 := (Real.sqrt_le_iff.mp (he.trans_le hb)).2

lemma mean_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {C : ℝ}
    (hm : MemLp X 1 P) (hb : lpNorm X 1 P ≤ C) :
    Integrable X P ∧ (∫ ω, X ω ∂P) ≤ C := by
  refine ⟨memLp_one_iff_integrable.mp hm,?_⟩
  rw [lpNorm_one_eq_integral_norm hm.aestronglyMeasurable] at hb
  have h := (norm_integral_le_integral_norm X).trans hb
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

end TetrominoDeposition.Ring.PoissonEstimates
