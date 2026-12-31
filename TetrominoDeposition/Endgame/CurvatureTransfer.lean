/-
Le Chen. Translate each clock section on an interval containing every start. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureTilt
public import TetrominoDeposition.Endgame.CurvatureShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {t : ℕ} {N : Ω → ℕ} {ν : Gaussian.Law} [IsProbabilityMeasure ν]
  {d : ℝ≥0} {α : unitInterval}

lemma Covers.translated (h : Covers P D t N) (hc : MarkedClocks α P D.N D.A)
    (hw : Gaussian.Walk ν d) (hd : 0 < d) (hl : LocalBounds P D ν)
    {p : ℝ} (hp : |p| ≤ 1) :
    D.slopeMean P ν t p =
      transform (P.prod ν) (D.gain t 0) (linear N d) (quadratic N d) p := by
  have ht := h.tilt_int hc hw hl p
  have hk : Integrable (weighted D t N d p) (P.prod ν) :=
    (h.envelope hw hd hc hl).integrable hp
  unfold LocalData.slopeMean
  change _ = ∫ w, weighted D t N d p w ∂P.prod ν
  rw [integral_prod _ ht, integral_prod _ hk]
  refine integral_congr_ae ?_
  filter_upwards [h.covers, ht.prod_right_ae, hk.prod_right_ae] with ω hω hi he
  let F := fun X => D.gain t 0 (ω, X)
  have mf : Measurable F := (gain_meas hc t 0).comp (measurable_const.prodMk measurable_id)
  have hs : (fun X => D.tiltValue t p (ω,X)) =ᵐ[ν] fun X => F (shifted (N ω) p X) := by
    filter_upwards [hw.1] with X hX
    have hheight : height (D.N ω) (D.A ω) t 0 (fun i => X i + p*i) =
        height (D.N ω) (D.A ω) t 0 (shifted (N ω) p X) := by
      apply height_agree hω.1
      intro q hq
      rw [shifted, overlap_symm (hω.2.2 q hq)]
    simp only [F, LocalData.tiltValue, LocalData.gain, NNReal.coe_natCast, hheight]
    rw [show shifted (N ω) p X 0 = 0 by simp [shifted, hX], sub_zero]
  exact (integral_congr_ae hs).trans (walk_shift hd hw hω.2.1 mf p (hi.congr hs) he)

lemma Covers.mean_deriv (h : Covers P D t N) (hc : MarkedClocks α P D.N D.A)
    (hw : Gaussian.Walk ν d) (hd : 0 < d) (hl : LocalBounds P D ν) :
    (∀ᶠ p : ℝ in 𝓝 0, Integrable (D.tiltValue t p) (P.prod ν) ∧
      DifferentiableAt ℝ (D.slopeMean P ν t) p) ∧
    HasDerivAt (deriv (D.slopeMean P ν t)) (D.response P ν t) 0 ∧
    Integrable (fun w => D.gain t 0 w * centered N d w) (P.prod ν) ∧
    (d : ℝ)^2 * D.response P ν t =
      ∫ w, D.gain t 0 w * centered N d w ∂P.prod ν := by
  have he := h.envelope hw hd hc hl
  have hsmall : ∀ᶠ p : ℝ in 𝓝 0, |p| < 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  have hs : D.slopeMean P ν t =ᶠ[𝓝 0]
      transform (P.prod ν) (D.gain t 0) (linear N d) (quadratic N d) :=
    hsmall.mono fun p hp => h.translated hc hw hd hl hp.le
  constructor
  · filter_upwards [hsmall, hs.eventuallyEq_nhds] with p hp hp'
    exact ⟨h.tilt_int hc hw hl p, ((he.first hp).2.congr_of_eventuallyEq hp').differentiableAt⟩
  have h₂ := he.second.2.congr_of_eventuallyEq hs.deriv
  have hr := h₂.deriv
  refine ⟨by unfold LocalData.response; rw [hr]; exact h₂, ?_, ?_⟩
  · refine (he.second.1.const_mul ((d : ℝ)^2)).congr ?_
    exact ae_of_all _ fun w => scaled_kernel (by exact_mod_cast hd : 0 < (d : ℝ)) _ w
  · unfold LocalData.response
    rw [hr, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w =>
      scaled_kernel (by exact_mod_cast hd : 0 < (d : ℝ)) _ w)

end TetrominoDeposition.Endgame.Curvature
