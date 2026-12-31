/-
Le Chen. L:mix-a5: all moments of the first increment, with constants
that do not depend on the fraction, from the spatial test at slope one and distance one. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SpatialMomentsTarget
public import TetrominoDeposition.Mix.StretchedMoments
public import TetrominoDeposition.Mix.PriceCount

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Graphical (Time)

universe v

/-- The sum over the dyadic radii of the tests. -/
lemma radii_sum {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) {Y : ℝ} (hY : 1 ≤ Y) :
    Summable (fun e : ℕ => C * Real.exp (-(c * (2^e * Y) ^ (1/2:ℝ)))) ∧
      ∑' e : ℕ, C * Real.exp (-(c * (2^e * Y) ^ (1/2:ℝ))) ≤
        C / (1 - Real.exp (-(c/4))) * Real.exp (-c * Y ^ (1/2:ℝ)) := by
  set u := Y ^ (1/2:ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hY (by norm_num)
  set q := Real.exp (-(c/4)) with hq
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have s2 : (5/4:ℝ) ≤ (2:ℝ) ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have pt (e : ℕ) : C * Real.exp (-(c * (2^e * Y) ^ (1/2:ℝ))) ≤ C * Real.exp (-c * u) * q^e := by
    have e1 : ((2:ℝ)^e * Y) ^ (1/2:ℝ) = ((2:ℝ) ^ (1/2:ℝ))^e * u := by
      rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (e:ℝ)]
    have e2 : 1 + (e:ℝ) * (1/4) ≤ ((2:ℝ) ^ (1/2:ℝ))^e := by
      have := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/4 by norm_num) e
      exact this.trans (pow_le_pow_left₀ (by norm_num) (by linarith) e)
    have e3 : u + e * (1/4) ≤ ((2:ℝ) ^ (1/2:ℝ))^e * u := by
      have g1 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ u by linarith)
      have g2 : (e:ℝ) * (1/4) ≤ e * (1/4) * u := le_mul_of_one_le_right (by positivity) hu1
      linarith
    rw [mul_assoc, e1, hq, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have := mul_le_mul_of_nonneg_left e3 hc.le
    linarith
  have hg : Summable fun e : ℕ => C * Real.exp (-c * u) * q^e :=
    (summable_geometric_of_lt_one q0 q1).mul_left _
  have hf := hg.of_nonneg_of_le (fun e => by positivity) pt
  refine ⟨hf,(hf.tsum_le_tsum pt hg).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one q0 q1]
  ring

/-- The tail of the first increment. -/
lemma first_tail (hS : UniformSpatialSlope.{v}) : ∃ C c : ℝ, 0 < c ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), 0 ≤ T → ∀ r : ℝ, 1 ≤ r →
      X.law.real {ω | r < |priceGap X T 1 ω|} ≤ C * Real.exp (-c * r ^ (1/2:ℝ)) := by
  obtain ⟨p,-,hS⟩ := hS
  obtain ⟨C,c,hC,hc,hS⟩ := hS (1/2) (by norm_num) (by norm_num)
  refine ⟨C / (1 - Real.exp (-(c/4))),c,hc,fun S _ X T hT r hr => ?_⟩
  obtain ⟨F,-,hF⟩ := hS X.α X.pos 1 one_pos le_rfl T.toNNReal 0 1 le_rfl (r-1) (by linarith)
  obtain ⟨f1,f2⟩ := hF S X rfl
  have hr1 : ((1:ℕ):ℝ) + (r-1) = r := by push_cast; ring
  simp only [hr1, Real.one_rpow, mul_one, show (1:ℝ) - 1/2 = 1/2 by norm_num] at f1 f2
  obtain ⟨s1,s2⟩ := radii_sum hC.le hc hr
  refine le_trans ?_ s2
  refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun e => by positivity) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun e => by positivity) s1]
  refine (measure_mono_ae ?_).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun e =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (f2 e)))
  filter_upwards [f1] with ω hω hg
  refine mem_iUnion.2 (hω ⟨1,by simp,?_⟩)
  rw [Real.coe_toNNReal _ hT, abs_sub_comm]
  have hg' : r < |X.score 0 T 0 0 ω - X.score 0 T 0 ((1:ℕ):ℤ) ω| := hg
  push_cast at hg' ⊢
  linarith

/-- **The first bond.** All its moments, with constants chosen before the fraction. -/
theorem first_moments (hS : UniformSpatialSlope.{v}) : ∃ K : ℕ → ℝ,
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → ∀ q : ℕ, 1 ≤ q →
      Integrable (fun ω => |priceGap X T 1 ω| ^ q) X.law ∧
        ∫ ω, |priceGap X T 1 ω| ^ q ∂X.law ≤ K q := by
  obtain ⟨C,c,hc,tail⟩ := first_tail hS
  refine ⟨fun q => stretchedMoment (max C (Real.exp (c * 1 ^ (1/2:ℝ)))) c (1/2) q,?_⟩
  intro S _ X T hT q hq
  exact stretched_moment_from (gap_meas X hT 1) hc (by norm_num)
    (fun r _ hr => tail S X T (X.pos.le.trans hT) r hr) hq

end TetrominoDeposition.Mix
