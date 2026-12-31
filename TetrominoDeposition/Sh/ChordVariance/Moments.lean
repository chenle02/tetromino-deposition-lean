/-
Le Chen. P:sh-chord U3, Chapter 20. Translate both moment bounds to physical time. The L²
comparison is the argument of Mix/Strict.lean, here starting from the ENNReal upper bound of
ChordNorm.
-/
module

public import TetrominoDeposition.Sh.ChordTarget
public import TetrominoDeposition.LineVariance.LineModelProof

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh.ChordVariance

open Graphical LineVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

/-- A probability-space norm of order at least two controls the variance. -/
theorem variance_norm {f : Ω → ℝ} {p : ENNReal} {M : ℝ} (hp : 2 ≤ p) (hM : 0 ≤ M)
    (hf : MemLp f p P) (hb : eLpNorm f p P ≤ ENNReal.ofReal M) : variance f P ≤ M ^ 2 := by
  have h₂ : MemLp f 2 P := hf.mono_exponent hp
  have hn : (eLpNorm f 2 P).toReal ≤ M := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans hb)
    rwa [ENNReal.toReal_ofReal hM] at h
  rw [h₂.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hn
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hn
  rw [show (2:ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at hn
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h
  exact (variance_le_expectation_sq hf.aestronglyMeasurable).trans h

/-- The flat score at age λt is the height at physical time t.
Centering by the speed is a deterministic translation. -/
theorem physical {C r : ℝ} {p : ℕ} (hp : 2 ≤ (p : ENNReal))
    (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (hC : 0 < C) (t : Time)
    (ht : 1 ≤ chordClock μ * (t : ℝ))
    (bound : ChordNorm μ P N B p (chordClock μ * t) 0 0
      (C * (chordClock μ * t) ^ r)) :
    lineVariance P N B t ≤ C^2 * chordClock μ ^ (r+r) * (t : ℝ) ^ (r+r) := by
  let s := chordClock μ * (t : ℝ)
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one ht
  have ht' : chordTime μ s = t := by
    rw [chordTime, show s / chordClock μ = t from mul_div_cancel_left₀ _ hμ.ne',
      Real.toNNReal_coe]
  let c := s * chordSpeed μ P N B 0
  let f := fun ω => chordScore μ N B s 0 0 ω - c
  have he : (fun ω => (lineHeight (N ω) (B ω) t 0 : ℝ)) =ᵐ[P] fun ω => f ω + c := by
    filter_upwards [(depth_and_good h.1).2] with ω hω
    simp only [f, sub_add_cancel, chordScore, ht']
    exact (height_paths hω (B ω)).score t 0
  have hf : MemLp f p P := bound.1
  rw [lineVariance, variance_congr he, variance_add_const hf.aestronglyMeasurable]
  have hv := variance_norm hp (show 0 ≤ C * s ^ r by positivity) hf bound.2
  rw [mul_pow, sq (s ^ r), ← Real.rpow_add hs, show s = chordClock μ * t from rfl,
    Real.mul_rpow hμ.le (NNReal.coe_nonneg t), ← mul_assoc] at hv
  exact hv

/-- A bound of exponent 1/16 in L⁸⁰ contradicts the required unbounded
limsup, even if the physical clock rate is less than one. -/
theorem no_extreme_bound {C : ℝ} (hμ : 0 < chordClock μ) (h : Inputs μ P N B)
    (hC : 0 < C) (large : ChordVarianceLarge P N B)
    (bound : ∀ s : ℝ, 1 ≤ s → ∀ y : ℤ,
      ChordNorm μ P N B 80 s 0 y (C * s ^ (1 / 16 : ℝ))) : False := by
  let K := C ^ 2 * chordClock μ ^ (1 / 8 : ℝ)
  obtain ⟨t, hlarge, ht⟩ := ((large K).and_eventually
    (eventually_ge_atTop (1 / chordClock μ).toNNReal)).exists
  have h₁ : 1 / chordClock μ ≤ (t : ℝ) := by
    have ht' := NNReal.coe_le_coe.mpr ht
    rwa [Real.coe_toNNReal _ (by positivity)] at ht'
  have ht₀ : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) h₁
  have hs : 1 ≤ chordClock μ * (t : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hμ).mp h₁
  have hv := physical (p := 80) (r := 1/16) (by norm_num) hμ h hC t hs (bound _ hs 0)
  rw [show (1/16 : ℝ) + 1/16 = 1/8 by norm_num] at hv
  apply hlarge.not_ge
  rw [Real.rpow_neg ht₀.le, inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity)).mpr hv

/-- Uniform variance control for the physical times not covered by the
normalized moment hypothesis. -/
def shortCap (μ : Measure Mark) : ℝ :=
  Real.exp (Real.exp 8 * (24 * (1 / chordClock μ)))

theorem short_time (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (t : Time)
    (ht : chordClock μ * (t : ℝ) ≤ 1) : lineVariance P N B t ≤ shortCap μ := by
  have ht' : (t : ℝ) ≤ 1 / chordClock μ := by
    rw [le_div_iff₀ hμ, mul_comm]
    exact ht
  have hm := height_moments h t 0
  have h₂ := hm.power 2 (by norm_num)
  refine (variance_le_expectation_sq h₂.aestronglyMeasurable).trans
    ((integral_mono h₂.integrable_sq (hm.exponential 2) ?_).trans
      ((hm.exponential_le 2 (by norm_num)).trans ?_))
  · intro ω
    dsimp only
    rw [two_mul, Real.exp_add, ← sq]
    have he := Real.add_one_le_exp (lineHeight (N ω) (B ω) t 0 : ℝ)
    apply pow_le_pow_left₀ (by positivity)
    linarith
  · unfold shortCap
    rw [show (4:ℝ)*2 = 8 by norm_num, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (by norm_num))
      (Real.exp_pos _).le

end TetrominoDeposition.Sh.ChordVariance
