/-
Le Chen. The covariance cost of an error small in every fixed norm. Book, Chapter 16.
-/
module

public import Mathlib.Probability.Moments.Variance
public import TetrominoDeposition.Endgame.TripleRestrictionTarget
public import TetrominoDeposition.Endgame.TripleMomentsBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple

variable {Ω : Type} [MeasurableSpace Ω] {g l y : Ω → ℝ}

section Fixed

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {C : ℝ}

lemma second_variance (hy : Measurable y)
    (h : Integrable (fun x => |y x| ^ 2) ν ∧ (∫ x, |y x| ^ 2 ∂ν) ≤ C) :
    MemLp y 2 ν ∧ variance y ν ≤ C := by
  simp only [sq_abs] at h
  exact ⟨(memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mpr h.1,
    (variance_le_expectation_sq hy.aestronglyMeasurable).trans h.2⟩

lemma fourth_variance (hy : Measurable y)
    (h : Integrable (fun x => |y x| ^ 4) ν ∧ (∫ x, |y x| ^ 4 ∂ν) ≤ C) :
    MemLp (fun x => y x ^ 2) 2 ν ∧ variance (fun x => y x ^ 2) ν ≤ C := by
  apply second_variance (hy.pow_const (2 : ℕ))
  have he (x) : |y x ^ 2| ^ 2 = |y x| ^ 4 := by rw [abs_pow, ← pow_mul]
  simp_rw [he]
  exact h

/-- Test the two signs of the covariance by the variances of a l ± y. -/
lemma weighted_error (hg : MemLp g 2 ν) (hl : MemLp l 2 ν) (hy : MemLp y 2 ν)
    {a : ℝ} (ha : 0 ≤ a) :
    a * |covariance g y ν - covariance (fun x => g x - l x) y ν| ≤
      a ^ 2 * variance l ν + variance y ν := by
  rw [covariance_fun_sub_left hg hl hy, sub_sub_cancel]
  have hp := variance_nonneg (a • l + y) ν
  have hm := variance_nonneg (a • l - y) ν
  rw [variance_add (hl.const_smul a) hy, variance_smul, covariance_smul_left] at hp
  rw [variance_sub (hl.const_smul a) hy, variance_smul, covariance_smul_left] at hm
  rw [show a * |covariance l y ν| = |a * covariance l y ν| by rw [abs_mul, abs_of_nonneg ha],
    abs_le]
  constructor <;> linarith only [hp, hm]

end Fixed

lemma size_fourth {b : ℕ → ℝ} {ε : ℝ} {n : ℕ} (hb : 1 ≤ b n) (hn : b n ≤ (n : ℝ)) :
    size b ε n ^ 4 ≤ (n : ℝ) ^ ((ε / 2 + 1) * 4) := by
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le (hb.trans hn)
  have h : size b ε n ≤ (n : ℝ) ^ (ε / 2 + 1) := by
    rw [Real.rpow_add hp, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hp.le _)
  have hs : 0 ≤ size b ε n :=
    mul_nonneg (Real.rpow_nonneg hp.le _) (zero_le_one.trans hb)
  convert pow_le_pow_left₀ hs h 4 using 1
  rw [← Real.rpow_mul_natCast hp.le]
  norm_num

/-- The cost can absorb any requested inverse power after paying for the
fourth moment of the endpoint difference. All estimates are in physical units. -/
lemma loss_error {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {b : ℕ → ℝ} {ε : ℝ} (he : 0 < ε) (hs : Doubling.Scale b)
    (hn : ∀ᶠ n : ℕ in atTop, b n ≤ (n : ℝ))
    (hg : Growth μ (size b ε) g) (hy : Growth μ (size b ε) y)
    (hl : ∀ L : ℝ, 0 < L → Growth μ (fun n => (n : ℝ) ^ (-L)) l) :
    Doubling.Negligible (fun n =>
      covariance g (fun x => y x ^ 2) (μ n) -
        covariance (fun x => g x - l x) (fun x => y x ^ 2) (μ n)) := by
  intro M hM
  let k := (ε / 2 + 1) * 4
  let L := M + k
  have hk : 0 < k := by unfold k; positivity
  have hL : 0 < L := add_pos hM hk
  obtain ⟨A, hA, ha⟩ := (hl L hL).2 2 (by decide)
  obtain ⟨C, hC, hc⟩ := hy.2 4 (by decide)
  obtain ⟨_, _, hd⟩ := hg.2 2 (by decide)
  obtain ⟨_, _, hb⟩ := hs
  refine ⟨A + C, add_pos hA hC, ?_⟩
  filter_upwards [ha, hc, hd, hb, hn] with n ha hc hd hb hn
  have ht : (1 : ℝ) ≤ n := hb.1.trans hn
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le ht
  have ha' := second_variance (hl L hL).1 ha
  have hc' := fourth_variance hy.1 hc
  have hpow : 0 < (n : ℝ) ^ L := Real.rpow_pos_of_pos hp _
  have hh : ((n : ℝ) ^ L) ^ 2 * variance l (μ n) ≤ A := by
    refine (mul_le_mul_of_nonneg_left ha'.2 (sq_nonneg ((n : ℝ) ^ L))).trans ?_
    rw [Real.rpow_neg hp.le]
    exact le_of_eq (by field_simp)
  apply (mul_le_mul_iff_right₀ hpow).mp
  refine (weighted_error (second_variance hg.1 hd).1 ha'.1 hc'.1 hpow.le).trans ?_
  calc
    _ ≤ A + C * (n : ℝ) ^ k :=
      add_le_add hh (hc'.2.trans (mul_le_mul_of_nonneg_left (size_fourth hb.1 hn) hC.le))
    _ ≤ (A + C) * (n : ℝ) ^ k := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right hA.le (Real.one_le_rpow ht hk.le)) _
    _ = (n : ℝ) ^ L * ((A + C) * (n : ℝ) ^ (-M)) := by
      rw [mul_left_comm, ← Real.rpow_add hp, show L + -M = k by unfold L; ring]

end TetrominoDeposition.Endgame.Triple
