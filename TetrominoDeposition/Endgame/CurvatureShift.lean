/-
Le Chen. Translate a finite segment by changing only its total increment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureRamp
public import TetrominoDeposition.Endgame.CurvatureKernel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}

/-- The residual profile is left fixed. The scalar variable has the
original variance and its mean is translated by twice r times p. -/
lemma scalar_shift (hd : 0 < d) {r : ℕ} (hr : 0 < r) {F : ℝ → ℝ} (hf : Measurable F)
    (p : ℝ) :
    (∫ z, F (z + 2*r*p) ∂gaussianReal 0 (((2*r : ℕ) : ℝ≥0) * d)) =
    ∫ z, kernel (F z) (z/d) (2*r/d) p ∂gaussianReal 0 (((2*r : ℕ) : ℝ≥0) * d) := by
  have h₀ : (((2*r : ℕ) : ℝ≥0) * d) ≠ 0 := by positivity
  have ht : Measurable (fun z : ℝ => z + 2*r*p) := measurable_id.add measurable_const
  rw [← integral_map ht.aemeasurable hf.aestronglyMeasurable,
    gaussianReal_map_add_const, zero_add, integral_gaussianReal_eq_integral_smul h₀,
    integral_gaussianReal_eq_integral_smul h₀]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul, gaussianPDFReal, kernel, sub_zero]
  rw [show -((z - 2*r*p)^2) / (2 * (↑(((2*r : ℕ) : ℝ≥0) * d) : ℝ)) =
      -z^2 / (2 * (↑(((2*r : ℕ) : ℝ≥0) * d) : ℝ)) + (z/d*p - 2*r/d*p^2/2) by
        push_cast
        have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
        field_simp
        ring, Real.exp_add]
  ring

lemma pair_integral (hw : Gaussian.Walk ν d) {r : ℕ}
    (F : Profile ℝ × ℝ → ℝ) (hm : Measurable F)
    (hi : Integrable (fun X => F (residual (-r) r X, deltaWalk r X)) ν) :
    (∫ X, F (residual (-r) r X, deltaWalk r X) ∂ν) =
      ∫ Y, ∫ z, F (Y,z) ∂gaussianReal 0 (((2*r : ℕ) : ℝ≥0) * d)
        ∂ν.map (residual (-r) r) := by
  let J := fun X => (residual (-r) r X, deltaWalk r X)
  have mj : Measurable J := (residual_meas _ _).prodMk (piece_meas _ _)
  have hj : ν.map J = (ν.map (residual (-r) r)).prod
      (gaussianReal 0 (((2*r : ℕ) : ℝ≥0) * d)) :=
    ((project_walk hw (show -(r:ℤ) ≤ r by omega)).map_prod_eq_prod_map_map
      (residual_meas _ _).aemeasurable (piece_meas _ _).aemeasurable).trans
      (congrArg (Measure.prod _) (delta_law hw r).map_eq)
  have h : Integrable F (ν.map J) :=
    (integrable_map_measure hm.aestronglyMeasurable mj.aemeasurable).mpr hi
  rw [hj] at h
  rw [← integral_prod F h, ← hj, integral_map mj.aemeasurable hm.aestronglyMeasurable]

def shifted (r : ℕ) (p : ℝ) (X : Profile ℝ) : Profile ℝ :=
  fun i => X i + p * overlap (-r) r i

lemma restore_shifted {r : ℕ} (hr : 0 < r) (p : ℝ) (X : Profile ℝ) :
    restore (-r) r (residual (-r) r X) (deltaWalk r X + 2*r*p) = shifted r p X := by
  have hn : ((r : ℤ) - -r).toNat = 2*r := by omega
  funext i
  unfold shifted restore residual
  simp only [restore, hn, Nat.cast_mul, Nat.cast_ofNat, deltaWalk, piece]
  field_simp
  ring

lemma walk_shift (hd : 0 < d) (hw : Gaussian.Walk ν d) {r : ℕ} (hr : 0 < r)
    {F : Profile ℝ → ℝ} (hf : Measurable F) (p : ℝ)
    (hi : Integrable (fun X => F (shifted r p X)) ν)
    (hk : Integrable (fun X => kernel (F X) (deltaWalk r X/d) (2*r/d) p) ν) :
    (∫ X, F (shifted r p X) ∂ν) =
      ∫ X, kernel (F X) (deltaWalk r X/d) (2*r/d) p ∂ν := by
  let A := fun w : Profile ℝ × ℝ => F (restore (-r) r w.1 (w.2 + 2*r*p))
  let C := fun w : Profile ℝ × ℝ => kernel (F (restore (-r) r w.1 w.2)) (w.2/d) (2*r/d) p
  have ma : Measurable A := hf.comp ((restore_meas _ _).comp
    (measurable_fst.prodMk (measurable_snd.add measurable_const)))
  have mc : Measurable C := by
    have hm := hf.comp (restore_meas (-(r : ℤ)) r)
    unfold C kernel
    exact hm.mul (by fun_prop)
  have ea : (fun X => A (residual (-r) r X, deltaWalk r X)) =
      (fun X => F (shifted r p X)) := by
    funext X
    exact congrArg F (restore_shifted hr p X)
  have ec : (fun X => C (residual (-r) r X, deltaWalk r X)) =
      (fun X => kernel (F X) (deltaWalk r X/d) (2*r/d) p) := by
    funext X
    dsimp [C]
    rw [show deltaWalk r X = piece (-r) r X from rfl, restore_eq]
  rw [← ea] at hi ⊢
  rw [← ec] at hk ⊢
  rw [pair_integral hw A ma hi, pair_integral hw C mc hk]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  exact scalar_shift hd hr (F := fun z => F (restore (-r) r Y z))
    (hf.comp ((restore_meas _ _).comp (measurable_const.prodMk measurable_id))) p

end TetrominoDeposition.Endgame.Curvature
