/-
Le Chen. Unit (iii) AffineTails lower tail: exponential bound for the second
conjunct from `low_iter_w`. With `K = A * D` the one-quarter scale, `c = 1/(2*A)`
independent of `D` and the model. Uses `hn` for `NearbySpec` (`wScoreR_lt_markov`
inside `one_low_bound`) and for the first conjunct `firstEvent` bound
(`one_low_bound` exceptional box cost). Instantiates `read` at `readScores`
with `scores_eq`. Ports `quarter_floor` from `Ages.TailUnits` (source only).
-/

module

public import TetrominoDeposition.Speed.AffineTails.LTLowIter
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma quarter_floor_lo (t : ℝ) : (1 / 4 : ℝ) ^ ⌊t⌋₊ ≤ Real.exp 6 * Real.exp (-t) := by
  have he : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _)
      (by linarith only [Real.exp_one_lt_three])
  refine (pow_le_pow_left₀ (by norm_num) he ⌊t⌋₊).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [Nat.lt_floor_add_one t]

lemma affineScore_eq_wScoreR_zero {S : Type v} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) (s : Time) (ω : S) (hn : good (N ω)) (he : exactDepth (N ω)) :
    affineScore P N B u ν 0 0 s ω = wScoreR P N B read u ν 0 0 (wCT 0 s) ω := by
  have h0s : (0 : Time) ≤ s := bot_le
  have hw : wCT (0 : Time) s = initialWindow s := by
    rw [wCT_eq h0s]
    rfl
  rw [hw, wScoreR_eq_winAffineScore (P := P) (N := N) (B := B) hread_eq u ν 0 0 _ ω hn he]
  exact (winAffineScore_initialWindow P N B u ν 0 0 s ω).symm

lemma second_conj_of_hn (hn : NearbySlopes.{v}) :
    ∀ α : unitInterval, 0 < (α : ℝ) → ∀ u ν h : ℝ, 0 < h → h ≤ 1 →
    ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
      (∀ θ : ℝ, |θ| ≤ h → velocity P N (marks ∘ B) (u + θ) =
        velocity P N (marks ∘ B) u + ν * θ) →
      ∀ T : ℝ, T₀ ≤ T → ∀ s : Time, (s : ℝ) ≤ T →
        let D := horizonScale (affineMean P N B u) T
        ∀ z : ℝ, 1 ≤ z →
          P.real {ω | affineScore P N B u ν 0 0 s ω < -(z * D)} ≤
            C * Real.exp (-(c * z)) := by
  classical
  obtain ⟨C_N, hC_N, hd_spec⟩ := nearbySpec_of_hn hn
  intro α hα u ν h hh hle
  obtain ⟨C_F, c_F, T₀F, hC_F, hc_F, hT₀F, hFspec⟩ := first_conj_of_hn hn α hα u ν h hh hle
  have hexp_den : (0 : ℝ) < 1 - Real.exp (-(c_F * h / 8)) := by
    have hlt : Real.exp (-(c_F * h / 8)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith only [hc_F, hh])
    linarith only [hlt]
  have hKP : (0 : ℝ) < 2 * C_F / (1 - Real.exp (-(c_F * h / 8))) :=
    div_pos (by linarith only [hC_F]) hexp_den
  have hKP8 : (0 : ℝ) < c_F / 8 := by linarith only [hc_F]
  obtain ⟨A₀P, hA₀P⟩ := exists_exp_mul_small hKP hKP8 (by norm_num : (0 : ℝ) < 1 / 32)
  obtain ⟨A₀B, hA₀B⟩ := exists_exp_mul_small hC_F hc_F (by norm_num : (0 : ℝ) < 1 / 16)
  set A : ℝ := max 16 (max (64 * C_N) (max A₀P A₀B)) with hA_def
  have hA16 : (16 : ℝ) ≤ A := by
    rw [hA_def]
    exact le_max_left _ _
  have hA_C : 64 * C_N ≤ A := by
    rw [hA_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hA_P : A₀P ≤ A := by
    rw [hA_def]
    exact (le_max_left A₀P A₀B).trans
      ((le_max_right (64 * C_N) (max A₀P A₀B)).trans (le_max_right 16 _))
  have hA_B : A₀B ≤ A := by
    rw [hA_def]
    exact (le_max_right A₀P A₀B).trans
      ((le_max_right (64 * C_N) (max A₀P A₀B)).trans (le_max_right 16 _))
  have hApos : (0 : ℝ) < A := by linarith only [hA16]
  have hCostB : C_F * Real.exp (-(c_F * A)) ≤ 1 / 16 := hA₀B A hA_B
  refine ⟨Real.exp 6, 1 / (2 * A), T₀F, Real.exp_pos _, by positivity, hT₀F, ?_⟩
  intro S _instMS P _instP N B hM hvel T hT s hs
  dsimp only
  have hre : ∀ n : Counts, good n → exactDepth n → ∀ b : Marks,
      readScores (n, b) = scores n b := fun n hn he b => scores_eq hn he b
  set D : ℝ := horizonScale (affineMean P N B u) T with hD_def
  have hD1 : (1 : ℝ) ≤ D := by
    rw [hD_def]
    exact horizonScale_ge_one hα hM u (le_trans hT₀F hT)
  have hD : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD1
  have hDne : D ≠ 0 := ne_of_gt hD
  have hAne : A ≠ 0 := ne_of_gt hApos
  have h1T : (1 : ℝ) ≤ T := le_trans hT₀F hT
  set g : ℝ := velocity P N (marks ∘ B) u with hg_def
  have hFbound : ∀ (s' : Time), (s' : ℝ) ≤ T → ∀ (m z : ℝ), 1 ≤ z →
      P.real (firstEvent N B u ν h g D m z s') ≤ C_F * Real.exp (-(c_F * z)) := by
    intro s' hs' m z hz
    have hb := hFspec S P N B hM hvel T hT s' hs' m z hz
    rw [hD_def, hg_def]
    exact hb
  have hCostP : (2 * C_F / (1 - Real.exp (-(c_F * h / 8)))) *
      Real.exp (-(c_F * (A / 8 + 1))) ≤ 1 / 32 := by
    have hexp_le : Real.exp (-(c_F * (A / 8 + 1))) ≤ Real.exp (-(c_F / 8 * A)) := by
      rw [Real.exp_le_exp]
      nlinarith only [hc_F]
    have h1 := mul_le_mul_of_nonneg_left hexp_le hKP.le
    exact le_trans h1 (hA₀P A hA_P)
  have hCostM : (C_N * D) / (A * D / 4) ≤ 1 / 16 := by
    have hRmark : (0 : ℝ) < A * D / 4 := by positivity
    apply (div_le_iff₀ hRmark).mpr
    have hmul := mul_le_mul_of_nonneg_right hA_C hD.le
    nlinarith only [hmul]
  have hK : (0 : ℝ) < A * D := mul_pos hApos hD
  have hOne : ∀ (y0 : ℤ) (e0 : Time), (e0 : ℝ) ≤ T → ∀ (s' : ℝ), 0 ≤ s' → s' ≤ (e0 : ℝ) →
      ∀ (G : Finset ℝ), (∀ p ∈ G, p ∈ Set.Icc 0 s') →
        P.real (⋃ p : ↥G, {ω : S |
          wScoreR P N B readScores u ν 0 y0 (wCT (Real.toNNReal ((e0 : ℝ) - p.val)) e0) ω <
            -(A * D)}) ≤ 1 / 4 := by
    intro y0 e0' he0T' s' hs' hse' G hG
    exact one_low_bound (read := readScores) hα hre hM u ν h hh hle hvel hd_spec h1T hC_F hc_F hD
      hg_def hD_def hFbound hA16 hCostP hCostB hCostM y0 hs' hse' (le_trans hse' he0T') he0T' G hG
  intro z hz
  set t : ℝ := (z * D) / (2 * (A * D)) with ht_def
  have ht0 : (0 : ℝ) ≤ t := by
    rw [ht_def]
    exact div_nonneg (mul_nonneg (le_trans zero_le_one hz) hD.le) (by linarith only [hK])
  have heq_t : t * (2 * (A * D)) = z * D := by
    rw [ht_def]
    exact div_mul_cancel₀ _ (ne_of_gt (by positivity : (0 : ℝ) < 2 * (A * D)))
  have hn_le : (⌊t⌋₊ : ℝ) * (2 * (A * D)) ≤ z * D := by
    rw [← heq_t]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le ht0) (by linarith only [hK])
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hzero_nn : Real.toNNReal ((s : ℝ) - (s : ℝ)) = (0 : Time) := by
    rw [sub_self]
    simp
  have hlow_iter := low_iter_w (P := P) (N := N) (B := B) (read := readScores) hα hre hM u ν
    (r := T) (K := A * D) (T := T) hK hOne ⌊t⌋₊ s (s : ℝ) ⟨hs0, hs⟩ le_rfl hs (0 : ℤ)
  rw [hzero_nn] at hlow_iter
  have hP_le : P.real {ω : S | affineScore P N B u ν 0 0 s ω < -(z * D)} ≤
      P.real {ω : S | wScoreR P N B readScores u ν 0 0 (wCT (0 : Time) s) ω <
        -((⌊t⌋₊ : ℝ) * (2 * (A * D)))} := by
    apply real_le_of_ae_subset P
    filter_upwards [search_event (cell_inputs hM).1] with ω hω hmem
    have heq := affineScore_eq_wScoreR_zero (P := P) (N := N) (B := B) (read := readScores)
      hre u ν s ω hω.1 hω.2
    change affineScore P N B u ν 0 0 s ω < -(z * D) at hmem
    change wScoreR P N B readScores u ν 0 0 (wCT (0 : Time) s) ω <
      -((⌊t⌋₊ : ℝ) * (2 * (A * D)))
    linarith only [hmem, heq, hn_le]
  have ht_c : t = (1 / (2 * A)) * z := by
    rw [ht_def]
    field_simp
  calc P.real {ω : S | affineScore P N B u ν 0 0 s ω < -(z * D)}
      ≤ P.real {ω : S | wScoreR P N B readScores u ν 0 0 (wCT (0 : Time) s) ω <
          -((⌊t⌋₊ : ℝ) * (2 * (A * D)))} := hP_le
    _ ≤ (1 / 4 : ℝ) ^ ⌊t⌋₊ := hlow_iter
    _ ≤ Real.exp 6 * Real.exp (-t) := quarter_floor_lo t
    _ = Real.exp 6 * Real.exp (-((1 / (2 * A)) * z)) := by rw [ht_c]

end AffineTails
end TetrominoDeposition.Speed
