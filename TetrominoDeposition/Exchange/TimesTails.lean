/-
Le Chen. Moments from an exponential tail, and the cost of a rare event by
Cauchy–Schwarz. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.TimesTarget
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

/-- Moments from the measures of the upper level sets. -/
lemma moment_levels {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {f : Ω → ℝ} {m : ℝ}
    (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) (hm : 0 < m) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ m) ∂P =
      ENNReal.ofReal m * ∫⁻ t in Ioi 0, P {ω | t < f ω} * ENNReal.ofReal (t ^ (m-1)) := by
  have hm1 : -1 < m-1 := by linarith
  have hI : ∀ x : ℝ, ∫ t : ℝ in 0..x, t ^ (m-1) = x ^ m / m := by
    intro x
    rw [integral_rpow (Or.inl hm1)]
    simp [Real.zero_rpow hm.ne']
  have h := lintegral_comp_eq_lintegral_meas_lt_mul P (f := f) (g := fun t => t ^ (m-1))
    (Eventually.of_forall h0) hf.aemeasurable
    (fun t _ => intervalIntegral.intervalIntegrable_rpow' hm1)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (le_of_lt ht) _)
  rw [← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  simp only [hI]
  rw [← ENNReal.ofReal_mul hm.le, mul_div_cancel₀ _ hm.ne']

/-- The m-th moment of the excess over a has a bound depending on c, C, m alone. -/
lemma excess_moment {c C m : ℝ} (hc : 0 < c) (hm : 1 ≤ m) : ∃ K : ℝ, 0 < K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (V : Ω → ℝ) (a : ℝ), Measurable V →
      (∀ y : ℝ, 0 ≤ y → P {ω | a + y < V ω} ≤ ENNReal.ofReal (C * Real.exp (-c*y))) →
      ∫⁻ ω, ENNReal.ofReal (max (V ω - a) 0 ^ m) ∂P ≤ ENNReal.ofReal K := by
  have hm0 : 0 < m := by linarith
  have hi : IntegrableOn (fun t : ℝ => t ^ (m-1) * Real.exp (-c*t)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := m-1) (b := c)
      (by linarith) one_pos hc
    simpa only [Real.rpow_one] using this
  let g : ℝ → ENNReal := fun t => ENNReal.ofReal (C * Real.exp (-c*t)) * ENNReal.ofReal (t^(m-1))
  have hg : ENNReal.ofReal m * ∫⁻ t in Ioi 0, g t ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have he : ∫⁻ t in Ioi 0, g t =
        ENNReal.ofReal C * ∫⁻ t in Ioi 0, ENNReal.ofReal (t^(m-1) * Real.exp (-c*t)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have h1 : 0 ≤ t^(m-1) := Real.rpow_nonneg (le_of_lt ht) _
      simp only [g]
      rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_mul h1]
      ring
    rw [he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi.lintegral_lt_top.ne
  refine ⟨(ENNReal.ofReal m * ∫⁻ t in Ioi 0, g t).toReal + 1, by positivity, ?_⟩
  intro Ω _ P V a hV hP
  have hY : Measurable fun ω => max (V ω - a) 0 := (hV.sub_const a).max measurable_const
  rw [moment_levels P hY (fun ω => le_max_right _ _) hm0]
  calc _ ≤ ENNReal.ofReal m * ∫⁻ t in Ioi 0, g t := by
        gcongr ENNReal.ofReal m * ?_
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        have hs : {ω | t < max (V ω - a) 0} = {ω | a + t < V ω} := by
          ext ω
          simp only [mem_ofPred_eq, lt_max_iff]
          constructor
          · rintro (h | h) <;> linarith
          · intro h; left; linarith
        simp only [g]
        rw [hs]
        gcongr
        exact hP t ht0.le
    _ = ENNReal.ofReal (ENNReal.ofReal m * ∫⁻ t in Ioi 0, g t).toReal :=
        (ENNReal.ofReal_toReal hg).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- E:tt-cost-event. The event need not be measurable. -/
lemma event_cost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Set Ω)
    {f : Ω → ENNReal} (hf : Measurable f) :
    ∫⁻ ω in E, f ω ∂P ≤ P E ^ (1/2 : ℝ) * (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1/2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.restrict E) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := f) aemeasurable_const hf.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ] at h
  refine h.trans ?_
  gcongr
  exact Measure.restrict_le_self

/-- Powers in the event bound. -/
lemma event_power {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Set Ω)
    {f : Ω → ENNReal} (hf : Measurable f) {p n A B u v : ℝ} (hn : 0 < n)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : P E ≤ ENNReal.ofReal (A * n^u))
    (hM : ∫⁻ ω, f ω ^ (2*p) ∂P ≤ ENNReal.ofReal (B * n^v)) :
    ∫⁻ ω in E, f ω ^ p ∂P ≤ ENNReal.ofReal ((A*B)^(1/2 : ℝ) * n^((u+v)/2)) := by
  have h := event_cost P E (hf.pow_const p)
  have h2 : ∀ ω, (f ω ^ p) ^ (2 : ℝ) = f ω ^ (2*p) := fun ω => by
    rw [← ENNReal.rpow_mul, mul_comm]
  simp only [h2] at h
  refine h.trans ?_
  have hu := Real.rpow_nonneg hn.le u
  have hv := Real.rpow_nonneg hn.le v
  calc _ ≤ ENNReal.ofReal (A * n^u) ^ (1/2 : ℝ) * ENNReal.ofReal (B * n^v) ^ (1/2 : ℝ) := by
        gcongr
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [show A * n^u * (B * n^v) = (A*B) * (n^u * n^v) by ring, ← Real.rpow_add hn,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn.le]
      congr 2
      ring

end TetrominoDeposition.Exchange
