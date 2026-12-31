/-
Le Chen. Iteration of the doubling B(J t) > 2 B(t) with monotonicity and positivity gives the
lower power ratio (t/s)^a bound on B(t) / B(s) with a = log 2 / log J, c = 1/2. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioDoubling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

namespace PhysicalScaleRatio

/-- Doubling at one factor `J > 1` above `t₂` plus monotonicity and positivity on `(0, ∞)`
implies a lower power ratio bound with `a = log 2 / log J > 0` and `c = 1/2`. -/
lemma lower_ratio_of_doubling {B : ℝ → ℝ} {J t₂ : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hmono : MonotoneOn B (Ioi 0))
    (hJ : 1 < J) (ht₂ : 1 ≤ t₂)
    (hdbl : ∀ t : ℝ, t₂ ≤ t → 2 * B t < B (J * t)) :
    ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ 1 ≤ t₀ ∧
      ∀ s t : ℝ, t₀ ≤ s → s ≤ t → c * (t / s) ^ a ≤ B t / B s := by
  have hJ0 : 0 < J := by linarith
  have hlogJ : 0 < Real.log J := Real.log_pos hJ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hJa : J ^ (Real.log 2 / Real.log J) = (2 : ℝ) := by
    rw [Real.rpow_def_of_pos hJ0]
    have hprod : Real.log J * (Real.log 2 / Real.log J) = Real.log 2 := by
      field_simp
    rw [hprod, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hrpow_pow : ∀ m : ℕ, (J ^ m) ^ (Real.log 2 / Real.log J) = (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Real.mul_rpow (pow_nonneg hJ0.le m) hJ0.le, ih, hJa, pow_succ]
  have hJpow1 : ∀ m : ℕ, (1 : ℝ) ≤ J ^ m :=
    fun m => one_le_pow₀ (le_of_lt hJ)
  refine ⟨Real.log 2 / Real.log J, (1 / 2 : ℝ), t₂,
    div_pos hlog2 hlogJ, by norm_num, ht₂, ?_⟩
  intro s t hts hst
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
  have hBs : 0 < B s := hpos s hs0
  have hBt : 0 < B t := hpos t ht0
  have hiter : ∀ m : ℕ, (2 : ℝ) ^ m * B s ≤ B (J ^ m * s) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hJs : s ≤ J ^ m * s := by
        calc s = 1 * s := (one_mul s).symm
          _ ≤ J ^ m * s := mul_le_mul_of_nonneg_right (hJpow1 m) hs0.le
      have htm : t₂ ≤ J ^ m * s := le_trans hts hJs
      have hd := hdbl (J ^ m * s) htm
      have hJ_eq : J ^ (m + 1) * s = J * (J ^ m * s) := by
        rw [pow_succ]
        ring
      rw [hJ_eq]
      have h2_eq : (2 : ℝ) ^ (m + 1) * B s = 2 * ((2 : ℝ) ^ m * B s) := by
        rw [pow_succ]
        ring
      rw [h2_eq]
      linarith
  have hex0 := (tendsto_pow_atTop_atTop_of_one_lt hJ).eventually_gt_atTop (t / s)
  have hex : ∃ k : ℕ, t / s < J ^ k := hex0.exists
  have h1div : (1 : ℝ) ≤ t / s := by
    apply (le_div_iff₀ hs0).mpr
    rw [one_mul]
    exact hst
  have hkne0 : Nat.find hex ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex
    rw [h0, pow_zero] at hspec
    linarith
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hup : t / s < J ^ (n + 1) := by
    have hspec := Nat.find_spec hex
    rw [hn_eq] at hspec
    exact hspec
  have hlo : J ^ n ≤ t / s := by
    have hmin := Nat.find_min hex (show n < Nat.find hex by omega)
    exact le_of_not_gt hmin
  have hlo' : J ^ n * s ≤ t := (le_div_iff₀ hs0).mp hlo
  have hBn_mono : B (J ^ n * s) ≤ B t := by
    apply hmono
    · exact Set.mem_Ioi.mpr (mul_pos (lt_of_lt_of_le one_pos (hJpow1 n)) hs0)
    · exact Set.mem_Ioi.mpr ht0
    · exact hlo'
  have h2nB : (2 : ℝ) ^ n * B s ≤ B t := le_trans (hiter n) hBn_mono
  have hrp := Real.rpow_le_rpow (div_nonneg ht0.le hs0.le) (le_of_lt hup) (le_of_lt (div_pos hlog2 hlogJ))
  rw [hrpow_pow (n + 1)] at hrp
  have hpow2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
    rw [pow_succ]
    ring
  rw [hpow2] at hrp
  apply (le_div_iff₀ hBs).mpr
  have hm := mul_le_mul_of_nonneg_right hrp hBs.le
  nlinarith [hm, h2nB]

end PhysicalScaleRatio

end TetrominoDeposition.Cell
