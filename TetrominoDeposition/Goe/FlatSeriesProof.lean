/-
Le Chen. Proof of `FlatSeries`: the one-time Airy₁ series at x is the GOE series at 2x. The
two definitions of the Airy function agree on the line, and each coefficient of one series
becomes the coefficient of the other under the shift of every coordinate by x.
-/
module

public import TetrominoDeposition.Goe.FlatSeriesTarget
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Goe

/-- The regularized series with one lower parameter, at a real point. -/
private lemma hgFun_ofReal (b w : ℝ) :
    Complex.regularizedHGFun 0 {(b : ℂ)} (w : ℂ) =
      ((∑' n : ℕ, w ^ n / ((n.factorial : ℝ) * Real.Gamma (b + n)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  change ∑' n, (Complex.regularizedHGFunSeries 0 {(b : ℂ)}) n (fun _ => (w : ℂ)) = _
  refine tsum_congr fun n => ?_
  have h : Complex.Gamma ((b : ℂ) + n) = (Real.Gamma (b + n) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  simp [Complex.regularizedHGFunSeries, Complex.regularizedHGFunCoeff, h]
  ring

private lemma three_cpow (a : ℝ) : (3 : ℂ) ^ (a : ℂ) = (((3 : ℝ) ^ a : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (by norm_num)]; norm_num

/-- The two definitions of the Airy function agree on the line. -/
public theorem airyAiReal_eq (x : ℝ) : airyAiReal x = airyAi x := by
  have h1 := hgFun_ofReal (2 / 3) (x ^ 3 / 9)
  have h2 := hgFun_ofReal (4 / 3) (x ^ 3 / 9)
  have p1 := three_cpow (-(2 / 3))
  have p2 := three_cpow (-(4 / 3))
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_ofNat] at h1 h2 p1 p2
  rw [airyAiReal, Complex.airyAi, show (-2 / 3 : ℂ) = -(2 / 3) by ring,
    show (-4 / 3 : ℂ) = -(4 / 3) by ring, p1, p2, h1, h2, airyAi]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [mul_assoc, ← tsum_mul_left (a := x)]
  congr 2
  · refine tsum_congr fun k => ?_
    rw [add_comm (2 / 3 : ℝ), div_pow, ← pow_mul, div_div, mul_assoc]
  · refine tsum_congr fun k => ?_
    rw [add_comm (4 / 3 : ℝ), div_pow, ← pow_mul, div_div, mul_assoc, pow_succ]
    ring

/-- At one time the extended kernel is the Airy kernel cut below x. -/
private lemma cutKer_one (t x : ℝ) (p q : ({t} : Finset ℝ) × ℝ) :
    AiryFdd.airyRankCutKer {t} (fun _ => x) p q =
      if x < p.2 ∧ x < q.2 then airyAi (p.2 + q.2) else 0 := by
  obtain ⟨⟨u, hu⟩, a⟩ := p
  obtain ⟨⟨v, hv⟩, b⟩ := q
  obtain rfl := Finset.mem_singleton.mp hu
  obtain rfl := Finset.mem_singleton.mp hv
  simp [AiryFdd.airyRankCutKer, AiryFdd.airyRankGauge, AiryFdd.airyTimeRank,
    AiryFdd.airyExtendedKer, Finset.filter_singleton, airyAiReal_eq]

/-- The shift by x from the line to the sites at the single time t. -/
private def siteShift (t x : ℝ) : ℝ ≃ᵐ ({t} : Finset ℝ) × ℝ where
  toFun s := (default, s + x)
  invFun p := p.2 - x
  left_inv s := by simp
  right_inv p := Prod.ext (Subsingleton.elim _ _) (by simp)
  measurable_toFun := measurable_const.prodMk (measurable_id.add_const x)
  measurable_invFun := measurable_snd.sub_const x

private lemma siteShift_measurePreserving (t x : ℝ) :
    MeasurePreserving (siteShift t x) volume (AiryFdd.airySiteMeasure {t}) := by
  have h : MeasurePreserving (Prod.mk (default : ({t} : Finset ℝ))) (volume : Measure ℝ)
      (AiryFdd.airySiteMeasure {t}) :=
    ⟨measurable_prodMk_left, by
      rw [AiryFdd.airySiteMeasure, Unique.count_eq_dirac, Measure.dirac_prod]⟩
  exact h.comp (measurePreserving_add_right volume x)

/-- One coefficient. -/
private lemma coeff_eq (t x : ℝ) (n : ℕ) :
    ∫ p : Fin n → ({t} : Finset ℝ) × ℝ,
        Matrix.det (fun i j => AiryFdd.airyRankCutKer {t} (fun _ => x) (p i) (p j))
        ∂(Measure.pi fun _ => AiryFdd.airySiteMeasure {t}) = airyMinors (2 * x) n := by
  have : SigmaFinite (AiryFdd.airySiteMeasure {t}) := by
    unfold AiryFdd.airySiteMeasure; infer_instance
  have hm : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin n => siteShift t x)
      (Measure.pi fun _ => volume) (Measure.pi fun _ => AiryFdd.airySiteMeasure {t}) :=
    measurePreserving_pi _ _ fun _ => siteShift_measurePreserving t x
  rw [← hm.integral_comp', airyMinors, ← Measure.restrict_pi_pi,
    ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have he (i : Fin n) : ((MeasurableEquiv.piCongrRight fun _ : Fin n => siteShift t x) s i).2 =
      s i + x := rfl
  simp only [cutKer_one, he, lt_add_iff_pos_left]
  by_cases hs : s ∈ univ.pi fun _ : Fin n => Ioi (0 : ℝ)
  · rw [indicator_of_mem hs]
    congr 1
    ext i j
    rw [ite_eq_left ⟨hs i (mem_univ i), hs j (mem_univ j)⟩, Matrix.of_apply]
    congr 1
    ring
  · rw [indicator_of_notMem hs]
    obtain ⟨i, hi⟩ : ∃ i, ¬ 0 < s i := by simpa [mem_univ_pi] using hs
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => ite_eq_right fun h => hi h.1

/-- **The factor two.** -/
public theorem flatSeries : FlatSeries := by
  intro t x
  unfold AiryFdd.kernelFredholmSeries AiryFdd.kernelFredholmCoeff goeCdf
  refine tsum_congr fun n => ?_
  rw [coeff_eq]
  ring

end TetrominoDeposition.Goe
