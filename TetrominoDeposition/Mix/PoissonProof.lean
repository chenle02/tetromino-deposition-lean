/-
Le Chen. The Poisson bound E:power-poisson, by a change of the mean and
Chebyshev's inequality, and its use at the waiting site. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Mix.PoissonTarget
public import TetrominoDeposition.Ring.PoissonMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

/-- Chebyshev at the mean ν. -/
lemma window_half {ν : ℝ≥0} {z : ℝ} (hz : 0 < z) (h : (ν : ℝ) / z ^ 2 ≤ 1 / 2) :
    1 / 2 ≤ (poissonMeasure ν).real {n : ℕ | |(n : ℝ) - ν| ≤ z} := by
  have hl : HasLaw (id : ℕ → ℕ) (poissonMeasure ν) (poissonMeasure ν) := HasLaw.id
  have hc := meas_ge_le_variance_div_sq (Ring.poisson_memLp measurable_id hl) hz
  rw [Ring.poisson_variance measurable_id hl, Ring.poisson_mean measurable_id hl] at hc
  have hr : (poissonMeasure ν).real {n : ℕ | z ≤ |(n : ℝ) - ν|} ≤ 1 / 2 :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hc).trans h
  have hs : ({n : ℕ | z ≤ |(n : ℝ) - ν|})ᶜ ⊆ {n : ℕ | |(n : ℝ) - ν| ≤ z} := by
    intro n hn
    rw [mem_compl_iff, mem_ofPred_eq, not_le] at hn
    exact hn.le
  have := measureReal_mono (μ := poissonMeasure ν) hs
  rw [probReal_compl_eq_one_sub .of_discrete] at this
  linarith

/-- The density between the two means, at a count of at most μ + 3z. -/
lemma change_mean {μ ν : ℝ≥0} {z : ℝ} (hμ : 0 < μ) (hz : 0 < z) (hν : (ν : ℝ) = μ + 2 * z) {n : ℕ}
    (hn : (n : ℝ) ≤ μ + 3 * z) :
    Real.exp (-(3 * z * Real.log (1 + 2 * z / μ))) * (poissonMeasure ν).real {n} ≤
      (poissonMeasure μ).real {n} := by
  have hm : 0 < (μ : ℝ) := hμ
  have hq : 0 < 1 + 2 * z / (μ : ℝ) := by positivity
  obtain ⟨l,hl⟩ : ∃ l, l = Real.log (1 + 2 * z / (μ : ℝ)) := ⟨_,rfl⟩
  have h0 : 0 ≤ l := hl ▸ Real.log_nonneg (by have : 0 ≤ 2 * z / (μ : ℝ) := by positivity
                                              linarith)
  have h1 : (μ : ℝ) * l ≤ 2 * z := by
    have := Real.log_le_sub_one_of_pos hq
    rw [← hl, add_sub_cancel_left, le_div_iff₀ hm] at this
    linarith
  have e : (ν : ℝ) = μ * Real.exp l := by
    rw [hl, Real.exp_log hq, hν]
    field_simp
  rw [← hl, poissonMeasure_real_singleton, poissonMeasure_real_singleton, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [show (ν : ℝ) ^ n = μ ^ n * Real.exp (n * l) by rw [e, mul_pow, Real.exp_natCast_mul]]
  calc Real.exp (-(3*z*l)) * (Real.exp (-ν) * (μ ^ n * Real.exp (n * l)))
      = Real.exp (-(3*z*l) + -ν + n*l) * μ ^ n := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp (-μ) * μ ^ n := by
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      have := mul_le_mul_of_nonneg_right hn h0
      rw [hν]
      nlinarith

/-- E:power-poisson. -/
theorem poissonWindow : PoissonWindow := by
  intro μ z hμ hz h
  let ν : ℝ≥0 := μ + 2 * z.toNNReal
  have hν : (ν : ℝ) = μ + 2 * z := by simp [ν, hz.le]
  have hI : {n : ℕ | (μ : ℝ) + z ≤ n ∧ (n : ℝ) ≤ μ + 3 * z} = {n : ℕ | |(n : ℝ) - ν| ≤ z} := by
    ext n
    simp only [mem_ofPred_eq, abs_le, hν]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hf : {n : ℕ | (μ : ℝ) + z ≤ n ∧ (n : ℝ) ≤ μ + 3 * z}.Finite :=
    (finite_Iic ⌊(μ : ℝ) + 3 * z⌋₊).subset fun n hn => Nat.le_floor hn.2
  have hh := window_half hz (by rw [hν]; exact h)
  rw [← hI, ← hf.coe_toFinset, ← sum_measureReal_singleton] at hh
  rw [← hf.coe_toFinset, ← sum_measureReal_singleton]
  calc _ ≤ Real.exp (-(3 * z * Real.log (1 + 2 * z / μ))) *
        ∑ n ∈ hf.toFinset, (poissonMeasure ν).real {n} := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n hn =>
          change_mean hμ hz hν ((hf.mem_toFinset.mp hn).2)

/-- The bound at the waiting site, from E:power-poisson with z = 6/√a. -/
theorem poissonExcess : PoissonExcess := by
  intro κ hκ hκ1 a ha ha1 μ h1 h2
  have hs : 0 < √a := Real.sqrt_pos.mpr ha
  have hq : √a*√a = a := Real.mul_self_sqrt ha.le
  have hμ : 0 < (μ:ℝ) := lt_of_lt_of_le (by have : 0 < 1-a := by linarith
                                            positivity) h1
  have m1 : κ/8 ≤ a*μ := by
    have := mul_le_mul_of_nonneg_left h1 ha.le
    have e : a*(κ/4*((1-a)/a)) = κ/4*(1-a) := by field_simp
    nlinarith
  have m2 : a*μ ≤ κ/2 := by
    have := mul_le_mul_of_nonneg_left h2 ha.le
    have e : a*(κ/2*((1-a)/a)) = κ/2*(1-a) := by field_simp
    nlinarith
  have s1 : √a ≤ 3/4 := by nlinarith
  have hz : 0 < 6/√a := by positivity
  have key : (6/√a)^2 = 36/a := by rw [div_pow, Real.sq_sqrt ha.le]; norm_num
  have hw := poissonWindow μ (6/√a) (by exact_mod_cast hμ) hz (by
    rw [key, div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    have : (6/√a)*a = 6*√a := by rw [div_mul_eq_mul_div, div_eq_iff hs.ne']; nlinarith
    nlinarith)
  refine le_trans ?_ (hw.trans (measureReal_mono ?_))
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
    have hl : Real.log (1+2*(6/√a)/μ) ≤ 2*(6/√a)/μ := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1+2*(6/√a)/μ by positivity)
      linarith
    calc 3*(6/√a)*Real.log (1+2*(6/√a)/μ) ≤ 3*(6/√a)*(2*(6/√a)/μ) := by gcongr
      _ = 216/(a*μ) := by
        have : 3*(6/√a)*(2*(6/√a)/μ) = 6*(6/√a)^2/μ := by ring
        rw [this, key]; field_simp; norm_num
      _ ≤ 216/(κ/8) := by gcongr
      _ = 1728/κ := by field_simp; norm_num
  · rintro n ⟨h3,h4⟩
    have e : √a*(6/√a) = 6 := mul_div_cancel₀ _ hs.ne'
    constructor <;> nlinarith

end TetrominoDeposition.Mix
