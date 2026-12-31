/-
Le Chen. Proof of `FractionLimits`, step 8: the exponential moments of the scores are bounded with
one constant for all fractions in [0,1], and a function of polynomial growth is controlled by them.
-/
module

public import TetrominoDeposition.Mix.Frac.Words
public import TetrominoDeposition.Mix.Frac.Noise
import TetrominoDeposition.Graphical.Depth
import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Frac

open Graphical Cell

/-- One path carries the score, so the sum over the paths bounds its exponential. -/
lemma value_weight {n : Counts} {w : Noise} {r v : ℝ} {s : Time} {y : ℤ}
    (hf : (noiseRoutes r n w 0 s y).Finite) (hne : (noiseRoutes r n w 0 s y).Nonempty) :
    ENNReal.ofReal (Real.exp |value r n w v y s|) ≤
      ∑' p : noiseRoutes r n w 0 s y, ENNReal.ofReal (pathWeight y v 1 p) := by
  obtain ⟨p,hp,e⟩ := (hne.image fun p : List ℤ × ℤ × ℝ =>
    p.2.2 + v * ((p.2.1 : ℝ) - y)).csSup_mem (hf.image _)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_tsum (fun p : noiseRoutes r n w 0 s y => ENNReal.ofReal (pathWeight y v 1 p)) ⟨p,hp⟩)
  rw [value, ← e, pathWeight, one_mul]
  exact Real.exp_le_exp.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- The bound of the exponential moment. It does not see the fraction or the site. -/
def expBound (v : ℝ) (s : Time) : ℝ :=
  2 * Real.exp (s * (3 * Real.exp (2 + |v|) - 1 + Real.exp 1 / 2))

theorem value_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℝ} (h1 : a ≤ 1) {N : Ω → Counts} {W : Ω → Noise} (h : MixNoise a P N W)
    (v : ℝ) (y : ℤ) (s : Time) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp |value √a (N ω) (W ω) v y s|) ∂P ≤
      ENNReal.ofReal (expBound v s) := by
  obtain ⟨hf,-,hb⟩ := pathSum Ω P (1 - a) √a N W h.toCentredNoise (Real.sqrt_nonneg a)
    (Real.sqrt_le_one.mpr h1) 0 s bot_le y
  have hb := (hb |v| v 1 (abs_nonneg v) le_rfl one_pos).2
  obtain ⟨U,-,hU⟩ := noiseConstruction √a
  refine (lintegral_mono_ae ?_).trans (hb.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · filter_upwards [hf, (depth_and_good (N := N) (P := P) h.clocks).2, h.cadlag] with ω hω hn hw
    obtain ⟨p,hp,-⟩ := ((hU _ hn _ hw 0).2.2 0 s bot_le y).2.1
    exact value_weight hω ⟨p,hp⟩
  · rw [expBound]
    simp

/-- A function of polynomial growth is square-dominated by exponentials of the coordinates. -/
lemma growth_sq {m : ℕ} {F : (Fin m → ℝ) → ℝ} {C : ℝ} {p : ℕ}
    (hF : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ p) (x : Fin m → ℝ) :
    F x ^ 2 ≤ C ^ 2 * ((2 * p).factorial * Real.exp 1) * (1 + ∑ j, Real.exp |x j|) := by
  have hx : 0 ≤ 1 + ‖x‖ := by positivity
  have h1 : F x ^ 2 ≤ C ^ 2 * (1 + ‖x‖) ^ (2 * p) := by
    calc F x ^ 2 = |F x| ^ 2 := (sq_abs _).symm
      _ ≤ (C * (1 + ‖x‖) ^ p) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hF x) 2
      _ = _ := by ring
  have h2 : (1 + ‖x‖) ^ (2 * p) ≤ (2 * p).factorial * Real.exp (1 + ‖x‖) := by
    have := Real.pow_div_factorial_le_exp (1 + ‖x‖) hx (2 * p)
    rw [div_le_iff₀ (by positivity)] at this
    exact this.trans_eq (mul_comm _ _)
  have h3 : Real.exp ‖x‖ ≤ 1 + ∑ j, Real.exp |x j| := by
    have hs : 0 ≤ ∑ j, Real.exp |x j| := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    rcases isEmpty_or_nonempty (Fin m) with he | he
    · have : ‖x‖ = 0 := by rw [Subsingleton.elim x 0, norm_zero]
      rw [this, Real.exp_zero]
      linarith
    · obtain ⟨j,hj⟩ := Finite.exists_max fun j => ‖x j‖
      have : ‖x‖ ≤ |x j| := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hj
      have := (Real.exp_le_exp.mpr this).trans (Finset.single_le_sum
        (f := fun j => Real.exp |x j|) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j))
      linarith
  rw [Real.exp_add] at h2
  calc F x ^ 2 ≤ C ^ 2 * (1 + ‖x‖) ^ (2 * p) := h1
    _ ≤ C ^ 2 * ((2 * p).factorial * (Real.exp 1 * Real.exp ‖x‖)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
    _ = C ^ 2 * ((2 * p).factorial * Real.exp 1) * Real.exp ‖x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Cutting off at height K costs at most the square over K. -/
lemma cut_error {K : ℝ} (hK : 0 < K) (x : ℝ) : |x - max (-K) (min K x)| ≤ x ^ 2 / K := by
  rw [le_div_iff₀ hK]
  rcases le_total K x with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
  · rw [min_eq_right h]
    rcases le_total (-K) x with h' | h'
    · rw [max_eq_right h', sub_self, abs_zero, zero_mul]
      positivity
    · rw [max_eq_left h', abs_of_nonpos (by linarith)]
      nlinarith

/-- Limits pass through uniformly small errors. -/
lemma tendsto_of_cut {I : ℕ → ℝ} {L B : ℝ} {J : ℝ → ℕ → ℝ} {M : ℝ → ℝ}
    (hJ : ∀ K, 0 < K → Tendsto (J K) atTop (𝓝 (M K))) (hI : ∀ K, 0 < K → ∀ k, |I k - J K k| ≤ B / K)
    (hL : ∀ K, 0 < K → |L - M K| ≤ B / K) : Tendsto I atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : 0 < 3 * (|B| + 1) / ε := by positivity
  have hs : B / (3 * (|B| + 1) / ε) < ε / 3 := by
    rw [div_lt_iff₀ hK]
    have : ε / 3 * (3 * (|B| + 1) / ε) = |B| + 1 := by field_simp
    rw [this]
    linarith [le_abs_self B]
  obtain ⟨k₀,h₀⟩ := Metric.tendsto_atTop.mp (hJ _ hK) (ε / 3) (by linarith)
  refine ⟨k₀,fun k hk => ?_⟩
  have h1 := abs_le.mp (hI _ hK k)
  have h2 := abs_le.mp (hL _ hK)
  have h3 := abs_lt.mp (h₀ k hk)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end TetrominoDeposition.Mix.Frac
