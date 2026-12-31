/-
Le Chen. NegativeDriftSum: assembly by independence of the
one-factor MGF bounds and Markov's (Chernoff's) inequality.
-/
module

public import TetrominoDeposition.Speed.NegativeDriftSum.MomentBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Speed

theorem negativeDriftSum : NegativeDriftSum := by
  intro c lam₀ K hc hlam₀
  set K' := max K 1 with hK'_def
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  set lam := min (lam₀ / 2) (c * lam₀ ^ 2 / (16 * K')) with hlam_def
  set c' := lam * c / 2 with hc'_def
  have hlam : 0 < lam := lt_min (by linarith) (by positivity)
  have hc' : 0 < c' := by positivity
  have hle1 : lam ≤ lam₀ / 2 := min_le_left _ _
  have hle2 : lam ≤ c * lam₀ ^ 2 / (16 * K') := min_le_right _ _
  have hlam_abs : |lam| ≤ lam₀ := by
    rw [abs_of_pos hlam]
    linarith
  have hquad : 8 * lam ^ 2 * max K 1 / lam₀ ^ 2 ≤ lam * c / 2 := by
    have hstep : lam * (16 * K') ≤ c * lam₀ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hle2 (by positivity : (0 : ℝ) ≤ 16 * K')
      have heq : c * lam₀ ^ 2 / (16 * K') * (16 * K') = c * lam₀ ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (half_pos hlam).le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < lam₀ ^ 2)]
    change 8 * lam ^ 2 * K' ≤ lam * c / 2 * lam₀ ^ 2
    nlinarith
  refine ⟨lam, c', hlam, hc', ?_⟩
  intro Ω _ P _ k B hB_meas hB_indep hmom hmean x hx
  have h_int_one : ∀ i, Integrable (fun ω => Real.exp (lam * B i ω)) P := fun i =>
    NegativeDriftSum.exp_integrable_of_abs_le (hB_meas i) hlam₀ hlam_abs (hmom i).1
  have hmgf_one : ∀ i, mgf (B i) P lam ≤ Real.exp (-(lam * c / 2)) := fun i =>
    NegativeDriftSum.mgf_le_exp_half (hB_meas i) hlam₀ hlam hle1 (hmom i).1 (hmom i).2
      (hmean i) hquad
  have h_int_sum : Integrable (fun ω => Real.exp (lam * (∑ i ∈ Finset.univ, B i) ω)) P :=
    hB_indep.integrable_exp_mul_sum hB_meas (fun i _ => h_int_one i)
  have h_chernoff := measure_ge_le_exp_mul_mgf (X := ∑ i ∈ Finset.univ, B i) (μ := P)
    (-x) hlam.le h_int_sum
  have h_mgf_sum : mgf (∑ i ∈ Finset.univ, B i) P lam ≤ Real.exp (-(lam * c / 2) * k) := by
    rw [hB_indep.mgf_sum hB_meas Finset.univ]
    calc ∏ i ∈ Finset.univ, mgf (B i) P lam
        ≤ ∏ _i ∈ Finset.univ, Real.exp (-(lam * c / 2)) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) (fun i _ => hmgf_one i)
      _ = Real.exp (-(lam * c / 2) * k) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_natCast_mul]
          ring_nf
  have hset : {ω | -x ≤ (∑ i ∈ Finset.univ, B i) ω} = {ω | -x ≤ ∑ i, B i ω} := by
    ext ω
    simp
  rw [hset] at h_chernoff
  have hfinal : Real.exp (-lam * (-x)) * mgf (∑ i ∈ Finset.univ, B i) P lam ≤
      Real.exp (lam * x - c' * k) := by
    have h1 : Real.exp (-lam * (-x)) * mgf (∑ i ∈ Finset.univ, B i) P lam ≤
        Real.exp (-lam * (-x)) * Real.exp (-(lam * c / 2) * k) :=
      mul_le_mul_of_nonneg_left h_mgf_sum (Real.exp_pos _).le
    have h2 : Real.exp (-lam * (-x)) * Real.exp (-(lam * c / 2) * k) =
        Real.exp (lam * x - c' * k) := by
      rw [← Real.exp_add]
      congr 1
      rw [hc'_def]
      ring
    linarith
  exact le_trans h_chernoff hfinal

end TetrominoDeposition.Speed
