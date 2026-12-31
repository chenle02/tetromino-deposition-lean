/-
Le Chen. The profile bound at all distances at once, with a constant that
depends on the profile only through its moment constants. Book, Chapter 19, proof of
L:mix-local, the union over dyadic annuli.
-/
module

public import TetrominoDeposition.Mix.RestrictTarget
public import TetrominoDeposition.Mix.Restrict.Walks
public import TetrominoDeposition.Endgame.LocalProfileTail

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Restrict

open Graphical (Profile)
open Endgame (linearProfile oscEvent oscWeight weight_sum osc_ratio outside_cover real_union_series)

/-- Markov's inequality for the oscillation. -/
lemma rough_markov {U : ℕ → ℝ} {μ : Gaussian.Law} [IsProbabilityMeasure μ] (h : RoughBy U μ)
    {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (y : ℤ) {b : ℝ} (hb : 0 < b) :
    μ.real {P | b < Gaussian.oscillation m y P} ≤ max (U q) 1 * (Real.sqrt m / b) ^ (q:ℝ) := by
  obtain ⟨hi,hU⟩ := h q m y hq hm
  have h0 (P : Profile ℝ) : 0 ≤ Gaussian.oscillation m y P := Cell.SpatialOscillation.osc_pos _ _ _
  have h1 := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun P => pow_nonneg (h0 P) q) hi (b^q)
  have h2 : μ.real {P | b < Gaussian.oscillation m y P} ≤
      μ.real {P | b^q ≤ Gaussian.oscillation m y P ^ q} :=
    measureReal_mono fun P hP => pow_le_pow_left₀ hb.le (le_of_lt hP) q
  have hs : 0 ≤ (m:ℝ) ^ ((q:ℝ)/2) := by positivity
  rw [Real.div_rpow (Real.sqrt_nonneg _) hb.le, sqrt_half, Real.rpow_natCast, ← mul_div_assoc,
    le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
    (h1.trans (hU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)))

/-- The bound at all distances. The constant depends on U and M only. -/
theorem rough_tail (U : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M) : ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ], RoughBy U μ →
      ∀ B z : ℝ, 1 ≤ B → 1 ≤ z → ∀ y : ℤ,
        μ.real {P | ¬ linearProfile 2 B z y P} ≤ C * z ^ (-(M:ℝ)) := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  let G : ℝ := max (U (2*(M+2))) 1 * (2*(4*2)^2)^((M:ℝ)+2)
  have hK : 0 < max (U (2*(M+2))) 1 := lt_max_of_lt_right one_pos
  have hg : 0 < G := by unfold G; positivity
  have hw : 0 ≤ ∑' k, oscWeight k := tsum_nonneg fun k => by unfold oscWeight; positivity
  refine ⟨G * (∑' k, oscWeight k) + 1,by positivity,?_⟩
  intro μ _ hμ B z hb hz y
  refine (measureReal_mono (outside_cover one_le_two hb hz)).trans ?_
  have one (k : ℕ) : μ.real (oscEvent 2 B z y k) ≤ G*z^(-(M:ℝ))*oscWeight k := by
    let x := (k:ℝ)+1
    let n := ⌈x*z*B^2⌉₊
    have hx : 1 ≤ x := le_add_of_nonneg_left (by positivity)
    have h1 : 1 ≤ x*z*B^2 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hx hz) (one_le_pow₀ hb)
    have hn : 1 ≤ n := by exact_mod_cast h1.trans (Nat.le_ceil _)
    have hn' : (n:ℝ) ≤ 2*(x*z*B^2) :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ x*z*B^2)).le.trans (by linarith)
    refine (rough_markov (q := 2*(M+2)) hμ (by omega) hn y
      (by positivity : 0 < x*z*B/(4*2))).trans ?_
    have e : ((2*(M+2) : ℕ) : ℝ) = 2*((M:ℝ)+2) := by push_cast; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left
      (osc_ratio one_le_two hb hx hz hM0 (Nat.cast_nonneg n) hn') hK.le).trans_eq ?_
    unfold G oscWeight x
    ring
  refine (real_union_series μ _ (weight_sum.mul_left (G*z^(-(M:ℝ)))) one).trans ?_
  rw [tsum_mul_left]
  linarith only [show 0 < z ^ (-(M:ℝ)) by positivity]

end TetrominoDeposition.Mix.Restrict
