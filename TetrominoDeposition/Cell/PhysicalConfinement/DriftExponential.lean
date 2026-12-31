/-
Le Chen. Uniform exponential loss and the free-end budget. Book, Chapter 16 (E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.DriftTaylor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y H V : Ω → ℝ} {θ K c C : ℝ}

omit [IsProbabilityMeasure P] in
private lemma exp_budget (hm : Measurable Y) (hi : Integrable V P)
    (h : ∀ᵐ ω ∂P, Real.exp (θ * Y ω) ≤ V ω) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y ω)) ∂P) ≤ ENNReal.ofReal (∫ ω, V ω ∂P) := by
  have he : Integrable (fun ω => Real.exp (θ * Y ω)) P := by
    apply hi.mono' (Real.measurable_exp.comp (measurable_const.mul hm)).aestronglyMeasurable
    filter_upwards [h] with ω hw
    exact (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le hw
  rw [← ofReal_integral_eq_lintegral_ofReal he (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (integral_mono_ae he hi h)

lemma strip_exp_pair (hθ : 0 < θ) (hθ' : θ ≤ 1) (hk : θ*K ≤ 1)
    (hK : 0 < K) (hC : 0 < C) (hr : θ*(K^2 + 2*C) ≤ c/8)
    (hm : Measurable Y) (hi : Integrable Y P) (hg : (∫ ω, Y ω ∂P) ≤ -(c/4))
    (hf : Measurable H)
    (hu : ∀ᵐ ω ∂P, -K ≤ Y ω ∧ Y ω ≤ max (-K) (H ω))
    (hb : (∫⁻ ω, ENNReal.ofReal (Real.exp (2*H ω)) ∂P) ≤ ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ*Y ω)) ∂P) ≤ ENNReal.ofReal (1-θ*c/8) ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ*H ω)) ∂P) ≤ ENNReal.ofReal (1+C) := by
  let F := fun ω => Real.exp (2 * H ω)
  have hmF : Measurable F := Real.measurable_exp.comp (measurable_const.mul hf)
  have hpF : 0 ≤ᵐ[P] F := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hiF := (lintegral_ofReal_ne_top_iff_integrable hmF.aestronglyMeasurable hpF).mp
    (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hF : (∫ ω, F ω ∂P) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae hpF hmF.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hC.le)
  have hI := integrable_const (μ := P) (1:ℝ)
  constructor
  · have ha := hI.add (hi.const_mul θ)
    have hd := (integrable_const (K^2)).add (hiF.const_mul 2)
    refine (exp_budget hm (ha.add (hd.const_mul (θ^2))) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · filter_upwards [hu] with ω hw
      exact strip_taylor hθ hθ' hk hK hw.1 hw.2
    · rw [integral_add' ha (hd.const_mul _),integral_add' hI (hi.const_mul θ),
        integral_const_mul,integral_const_mul,integral_add' (integrable_const (K^2))
          (hiF.const_mul _), integral_const_mul,integral_const,integral_const,
          probReal_univ,one_smul,one_smul]
      linarith only [mul_le_mul_of_nonneg_left hg hθ.le,
        mul_le_mul_of_nonneg_left hr hθ.le,mul_le_mul_of_nonneg_left hF (sq_nonneg θ)]
  · refine (exp_budget hf (hI.add hiF)
      (Eventually.of_forall fun ω => exp_small hθ hθ' (H ω))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [integral_add' hI hiF,integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl hF

end TetrominoDeposition.Cell.PhysicalConfinement
