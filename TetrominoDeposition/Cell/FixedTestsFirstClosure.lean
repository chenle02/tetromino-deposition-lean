/-
Le Chen. FixedTests step 1 proved: the three tests at the first allowance. Book, Chapter 15.
M₀ = max(12/η, 2C + 4), C the oscillation constant at q = 2; t₀ makes α t ≥ 1 and B(t) ≥ max(1,
1/√α).
-/
module

public import TetrominoDeposition.Cell.FixedTestsSpatial
public import TetrominoDeposition.Cell.SpatialOscillationClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables FixedTests

universe u

theorem fixedTestsFirst : FixedTestsFirst.{u} := by
  intro α hα hFM hCS v B hv hB hinv hlim η hη
  obtain ⟨Kp, hKp⟩ := hFM
  obtain ⟨C, hC, hosc⟩ := spatialOscillation.{u}.1 Kp 2 (by norm_num)
  obtain ⟨C', -, hCS'⟩ := hCS
  have hα1 : (α:ℝ) ≤ 1 := α.2.2
  set d := Real.sqrt (α:ℝ) with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hα
  have hd1 : d ≤ 1 := by rw [hd]; simpa using Real.sqrt_le_sqrt hα1
  obtain ⟨T, hT⟩ := (tendsto_atTop.1 hlim) (max 1 (1/d)) |> eventually_atTop.1
  let M₀ := max (12/η) (2*C + 4)
  have hM2 : 2 ≤ M₀ := le_max_of_le_right (by linarith)
  have hM12 : 12/η ≤ M₀ := le_max_left _ _
  have hMC : 2*C + 4 ≤ M₀ := le_max_right _ _
  refine ⟨M₀, max (max T (1/(α:ℝ))) 1, hM2, ?_⟩
  intro Ω _ P _ N M hmc d' t ht D
  have htT : T ≤ (t:ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htα : 1/(α:ℝ) ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht1 : (1:ℝ) ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : (0:ℝ) < t := by linarith
  have hBt := hT t htT
  have hB1 : 1 ≤ B t := le_trans (le_max_left _ _) hBt
  have hBd : 1/d ≤ B t := le_trans (le_max_right _ _) hBt
  have hBpos : 0 < B t := by linarith
  have hvt := hv Ω P N M hmc
  have hmem' (s : Time) := (hCS' Ω P N M hmc s).1
  have hnorm' (s : Time) := (hCS' Ω P N M hmc s).2
  simp only [hvt] at hmem' hnorm'
  have hBD : B t ≤ D := le_allowance B t
  have hD1 : 1 ≤ D := hB1.trans hBD
  have hD0 : 0 < D := by linarith
  have hαt : 1 ≤ (α:ℝ) * t := by
    rw [div_le_iff₀ hα] at htα; linarith
  have hdB : d * (1 / B t) ≤ 1 := by
    rw [mul_one_div, div_le_one hBpos]
    exact hd1.trans hB1
  refine ⟨hαt, hBpos, hdB, hBD, ?_, ?_⟩
  · -- 1 ≤ d M₀ D
    have h1 : 1 ≤ d * B t := by rw [div_le_iff₀ hd0] at hBd; linarith
    show 1 ≤ d * (M₀ * D)
    have h2 : d * B t ≤ d * (M₀ * D) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hd0.le
    linarith
  -- the three tests
  have hK0 : 0 < M₀ * D := by positivity
  refine ⟨fun s hs => ?_, ?_⟩
  · -- test 1
    refine le_trans (test_one (P := P) (N := N) (M := M) (v := v 0) hmem' hnorm' B hs) ?_
    nlinarith
  -- tests 2 and 3
  set r : ℝ := M₀ * D / (1 / B t) with hr
  have hr0 : 0 < r := by positivity
  have hn1 : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hr0).ne'
  have hosc' := hosc Ω P (fun ω i => scoreFromZero N (marks ∘ M) .output 0 i t ω)
    (hKp Ω P N M hmc t ht1) ⌈r⌉₊ hn1 0
  have hA : (eLpNorm (fun ω => scoreFromZero N (marks ∘ M) .output 0 0 t ω - (t:ℝ) * v 0) 2
      P).toReal ≤ D := (norm_le_allowance hnorm' B le_rfl).trans (by linarith)
  obtain ⟨i2, h2⟩ := test_two (P := P) (N := N) (M := M) t ((t:ℝ) * v 0) r hr0.le
    (fun i => Competition.score_int hmc t i 0) (hmem' t) hA hosc'
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hvt] using i2
  · -- ∫ Y² ≤ (M₀ D)²
    have hceil : (⌈r⌉₊ : ℝ) ≤ (M₀ + 1) * D^2 := by
      have := Nat.ceil_lt_add_one hr0.le
      have hrD : r ≤ M₀ * D^2 := by
        rw [hr, div_div_eq_mul_div, div_one]
        have := mul_le_mul_of_nonneg_left hBD hK0.le
        nlinarith
      nlinarith
    have key : 2 * D^2 + 2 * C * ((M₀ + 1) * D^2) ≤ (M₀ * D)^2 := by
      have : 2 + 2 * C * (M₀ + 1) ≤ M₀^2 := by nlinarith
      nlinarith [sq_nonneg D]
    have hfin : 2 * D^2 + 2 * C * ⌈r⌉₊ ≤ (M₀ * D)^2 :=
      le_trans (by nlinarith [mul_le_mul_of_nonneg_left hceil (by linarith : (0:ℝ) ≤ 2 * C)])
        key
    simp only [hvt]
    exact h2.trans hfin
  · -- test 3
    have hk : (t:ℝ) * kappa (velocity P N (marks ∘ M)) (1 / B t) ≤ D := by
      rw [hvt, hinv t ht0]; exact hBD
    have hy : ∫ ω, |cen N M (velocity P N (marks ∘ M) 0) t ω| ∂P ≤ D := by
      rw [hvt]
      exact (l1_le_l2 (hmem' t)).trans hA
    have h3 := test_three hmc t (1 / B t) D (M₀ * D) hK0 hk hy
    have h12 : 12 * D / (M₀ * D) ≤ η := by
      rw [div_le_iff₀ hK0]
      have : 12 ≤ η * M₀ := by rw [div_le_iff₀ hη] at hM12; linarith
      nlinarith
    simp only [hvt] at h3 ⊢
    exact h3.trans h12

end TetrominoDeposition.Cell
