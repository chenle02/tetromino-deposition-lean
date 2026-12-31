/-
Le Chen. Fluctuations, tails and the second statement of the unit.
-/
module

public import TetrominoDeposition.Mix.ScoreTarget
public import TetrominoDeposition.Mix.ScoreSticky
public import TetrominoDeposition.Mix.ScoreEvery
public import TetrominoDeposition.Ages.ScoreSupplyConstants

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages

universe v

variable {S : Type*} [MeasurableSpace S] {u U p z β : ℝ}

lemma square_le_exp (y : ℝ) : y ^ 2 + 2 ≤ Real.exp y + Real.exp (-y) := by
  have key : ∀ x : ℝ, 0 ≤ x → x ^ 2 + 2 ≤ Real.exp x + Real.exp (-x) := by
    intro x hx
    have ht : 0 ≤ x / 2 := by positivity
    have h := Real.quadratic_le_exp_of_nonneg ht
    have h1 : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hF := Real.exp_pos (-(x / 2))
    generalize Real.exp (x / 2) = E at *
    generalize Real.exp (-(x / 2)) = F at *
    have h4 : 0 ≤ E ^ 2 - 1 - x * E := by
      have h5 : (1 + (x / 2) ^ 2 / 2) ^ 2 ≤ (E - x / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [sq_nonneg ((x / 2) ^ 2)]
    have h6 : (E ^ 2 - 1 - x * E) * F = E - F - x := by linear_combination (E - x) * h3
    have h7 : x ≤ E - F := by linarith [mul_nonneg h4 hF.le]
    have h8 : x ^ 2 ≤ (E - F) ^ 2 := pow_le_pow_left₀ hx h7 2
    nlinarith
  rcases le_total 0 y with h | h
  · exact key y h
  · have := key (-y) (neg_nonneg.mpr h)
    rwa [neg_sq, neg_neg, add_comm (Real.exp (-y))] at this

/-- Both signs of the centred moment bound, with K = 1+D in place of the pair 1+D², D. -/
lemma both_sides (X : Diagram S) (hU : 0 ≤ U) (hu : |u| ≤ U) (hp : 0 ≤ p) (hb : 0 ≤ β)
    (hi : β ≤ 1 / (2 * (1 + stickyGain U))) :
    let Y := fun ω => X.score 0 p u 0 ω - X.mean p u
    let M := fun ω => Real.exp (β * Y ω) + Real.exp (-(β * Y ω))
    Integrable M X.law ∧
      (∫ ω, M ω ∂X.law) ≤ 2 * Real.exp ((1 + stickyGain U) ^ 2 * β ^ 2 * p) ∧
      ∀ ω, Real.exp (β * |Y ω|) ≤ M ω := by
  intro Y M
  have hD := gain_pos hU
  have hi' : β ≤ 1 / (2 * stickyGain U) := hi.trans (by gcongr; linarith)
  obtain ⟨h₁,e₁⟩ := sticky_moment X hU hu hp (θ := β) (by rwa [abs_of_nonneg hb]) 0
  obtain ⟨h₂,e₂⟩ := sticky_moment X hU hu hp (θ := -β) (by rwa [abs_neg, abs_of_nonneg hb]) 0
  simp only [neg_mul, neg_sq] at h₂ e₂
  have hle : Real.exp ((1 + stickyGain U ^ 2) * β ^ 2 * p) ≤
      Real.exp ((1 + stickyGain U) ^ 2 * β ^ 2 * p) := by
    refine Real.exp_le_exp.mpr ?_
    gcongr
    nlinarith
  refine ⟨h₁.add h₂,?_,fun ω => ?_⟩
  · unfold M Y
    rw [integral_add h₁ h₂, two_mul]
    exact add_le_add (e₁.trans hle) (e₂.trans hle)
  · unfold M
    rcases le_total 0 (Y ω) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma sticky_tail (X : Diagram S) (hU : 0 ≤ U) (hu : |u| ≤ U) (hp : 0 < p) (hz : 0 ≤ z) :
    X.law.real {ω | z < |X.score 0 p u 0 ω - X.mean p u|} ≤
      2 * Real.exp (-(1 / (4 * (1 + stickyGain U) ^ 2)) * min (z ^ 2 / p) z) := by
  obtain ⟨β,hb,hi,he⟩ := ScoreSupply.parameter
    (show 1 ≤ 1 + stickyGain U by linarith [gain_pos hU]) hp hz
  obtain ⟨hm,hint,hmj⟩ := both_sides X hU hu hp.le hb hi
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (Real.exp_pos _).le.trans (hmj ω)) hm (Real.exp (β * z))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (β * z))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos (β * z)).le).trans
    (ht.trans (hint.trans ?_))
  · intro ω hw
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_of_lt (show z < |X.score 0 p u 0 ω - X.mean p u| from hw)) hb)).trans (hmj ω)
  · rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

/-- The fluctuation is at most 2(1+D)√p at every duration, short ones included. -/
lemma sticky_fluct (X : Diagram S) (hU : 0 ≤ U) (hu : |u| ≤ U) (hp : 0 ≤ p) :
    X.fluct p u ≤ 2 * (1 + stickyGain U) * √p := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [ScoreSupply.fluct_zero, Real.sqrt_zero, mul_zero]
  let K := 1 + stickyGain U
  have hK : 0 < K := by unfold K; linarith [gain_pos hU]
  let m := max 1 p
  have hm : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  let β := 1 / (2 * K * √m)
  have hsm : 1 ≤ √m := Real.one_le_sqrt.mpr hm
  have hβ : 0 < β := by unfold β; positivity
  have hx : K ^ 2 * β ^ 2 * m = 1 / 4 := by
    unfold β
    rw [div_pow, mul_pow, Real.sq_sqrt hm0.le]
    field_simp
    norm_num
  obtain ⟨hint,he,-⟩ := both_sides X hU hu hp.le hβ.le
    (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hsm))
  let Y := fun ω => X.score 0 p u 0 ω - X.mean p u
  let M := fun ω => Real.exp (β * Y ω) + Real.exp (-(β * Y ω))
  let x := K ^ 2 * β ^ 2 * p
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 / 4 := by
    rw [← hx]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hM : (∫ ω, M ω ∂X.law) - 2 ≤ 4 * x := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (show |x| ≤ 1 by rw [abs_of_nonneg hx0]; linarith))).2
    have he' : (∫ ω, M ω ∂X.law) ≤ 2 * Real.exp x := he
    nlinarith
  have hsp : 0 < √p := Real.sqrt_pos.mpr hp
  let r := 1 / (2 * K * √p)
  have hr : 0 < r := by unfold r; positivity
  have hpt (ω : S) : |Y ω| ≤ (r / (2 * β ^ 2)) * (M ω - 2) + 1 / (2 * r) := by
    have h := square_le_exp (β * Y ω)
    have h2 : β ^ 2 * |Y ω| ^ 2 ≤ M ω - 2 := by
      rw [sq_abs, ← mul_pow]
      change (β * Y ω) ^ 2 ≤ Real.exp (β * Y ω) + Real.exp (-(β * Y ω)) - 2
      linarith
    have h3 : (r / (2 * β ^ 2)) * (β ^ 2 * |Y ω| ^ 2) + 1 / (2 * r) - |Y ω| =
        (r * |Y ω| - 1) ^ 2 / (2 * r) := by
      field_simp
      ring
    have h4 : 0 ≤ (r * |Y ω| - 1) ^ 2 / (2 * r) := by positivity
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ r / (2 * β ^ 2) by positivity)]
  have hM2 : Integrable (fun ω => (r / (2 * β ^ 2)) * (M ω - 2)) X.law :=
    (hint.sub (integrable_const 2)).const_mul _
  have hiM : Integrable M X.law := hint
  have hi2 : Integrable (fun ω => (r / (2 * β ^ 2)) * (M ω - 2) + 1 / (2 * r)) X.law :=
    hM2.add (integrable_const _)
  have hY : Integrable (fun ω => |Y ω|) X.law :=
    ((ScoreSupply.score_int X p u).sub (integrable_const _)).abs
  calc
    X.fluct p u = ∫ ω, |Y ω| ∂X.law := rfl
    _ ≤ ∫ ω, ((r / (2 * β ^ 2)) * (M ω - 2) + 1 / (2 * r)) ∂X.law := integral_mono hY hi2 hpt
    _ = (r / (2 * β ^ 2)) * ((∫ ω, M ω ∂X.law) - 2) + 1 / (2 * r) := by
      rw [integral_add hM2 (integrable_const _),
        integral_const_mul, integral_sub hiM (integrable_const 2)]
      simp
    _ ≤ (r / (2 * β ^ 2)) * (4 * x) + 1 / (2 * r) := by gcongr
    _ = 2 * K * √p := by
      have hs := Real.sq_sqrt hp.le
      unfold x r
      field_simp
      rw [hs]
      ring

/-- **Unit F1, second statement.** One pair of constants for all positive fractions. -/
theorem uniformScoreBounds : UniformScoreBounds.{v} := by
  intro a ha
  let K := 1 + stickyGain (a + 1)
  have hU : 0 ≤ a + 1 := by linarith
  have hK : 1 ≤ K := by unfold K; linarith [gain_pos hU]
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let c := min (1 / 2 : ℝ) (1 / (4 * K ^ 2))
  let C := max 12 (2 * K)
  have hC : 12 ≤ C := le_max_left _ _
  refine ⟨c,C,by unfold c; positivity,by linarith,fun S _ X => ⟨fun u hu => ?_,?_⟩⟩
  · obtain ⟨h1,h2⟩ := ScoreSupply.speed X u
    refine ⟨fun p hp => ⟨ScoreSupply.score_int X p u,h1 p hp,?_⟩,
      ScoreSupply.fluct_cont X le_rfl,h2,fun p hp z hz => ?_⟩
    · exact (sticky_fluct X hU hu hp).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    · refine (sticky_tail X hU hu hp hz).trans ?_
      have hn : 0 ≤ min (z ^ 2 / p) z := le_min (by positivity) hz
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (1 / (4 * K ^ 2))) hn
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      change -c * _ ≥ -(1 / (4 * K ^ 2)) * _
      linarith
  · intro p hp z hz
    have hz' : 12 * (1 + p) ≤ z :=
      (mul_le_mul_of_nonneg_right hC (by linarith)).trans hz
    have hz0 : 0 ≤ z := by nlinarith
    refine (reach_tail X hp hz').trans ?_
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) (1 / (4 * K ^ 2))) hz0
    have he : Real.exp (-(1 / 2) * z) ≤ Real.exp (-c * z) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul (by linarith) he (Real.exp_pos _).le (by linarith)

end TetrominoDeposition.Mix
