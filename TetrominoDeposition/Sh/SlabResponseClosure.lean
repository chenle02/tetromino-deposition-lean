/-
Le Chen. T:sh-order. The proof of SlabResponseUpper. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Response.Clip

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame Endgame.Curvature

universe u

open Response in
/-- **W5.** -/
theorem slabResponseUpper : SlabResponseUpper.{u} := by
  intro ρ hρ v b A C c t₀ hA hC hc hb ν _ d hd hw hmom hdis
  have hcov : ResponseCovariance.{u} ρ v b C c t₀ ν d := by
    intro M hM
    obtain ⟨F, t₁, hF, h₁⟩ := hmom (2 * (M + 2) + 2) (by linarith)
    obtain ⟨H, t₂, hH, h₂⟩ := hdis (2 * (M + 2) + 2) (by positivity)
    have hfd := fourth_pos d
    refine ⟨2 * (3 * (4 * (F + H) + fourth d)), max t₀ (max t₁ t₂), by positivity, ?_⟩
    intro Ω _ P _ N hN hT t ht r hr
    obtain ⟨hB, -⟩ := hb t ((le_max_left ..).trans ht)
    have ht2 : (t : Time) ≤ 2 * (t : Time) := by
      rw [two_mul]; exact le_add_of_nonneg_right bot_le
    have h₁ := h₁ Ω P N hN hT t ((le_max_left ..).trans ((le_max_right ..).trans ht)) t ht2 0
    have h₂ := h₂ Ω P N hN hT t ((le_max_right ..).trans ((le_max_right ..).trans ht)) t ht2 0
    have hB' := zero_lt_one.trans_le hB
    obtain ⟨g, hg⟩ := exists_reads hN hρ v (t : Time)
    have hL := gain_L2 (ν := ν) hN hρ hw hg
    rw [cov_swap hg (depth_and_good hN).2]
    refine sum_doublings (K := fun r => covariance g (squareInc r) (P.prod ν)) hB' hM
      (by positivity) (cov_limit hN hρ hw hd hg) (fun r hr => ?_) r hr
    have hr₀ : (0 : ℝ) < r := (by positivity : (0 : ℝ) < b t ^ 2).trans_le hr
    have ha : 1 ≤ (r : ℝ) / b t ^ 2 := (one_le_div (by positivity)).mpr hr
    obtain ⟨e, he⟩ := exists_clips hN hρ v (t : Time) r (b t * (r / b t ^ 2))
    have hx := h₂ _ ha
    rw [div_mul_cancel₀ _ (by positivity : b t ^ 2 ≠ 0)] at hx
    have hS := clip_error (ν := ν) hN hρ hg hB (by positivity : 0 < M + 2) hr he h₁ hx
    rw [cov_diff hN hρ hw hd he (by exact_mod_cast hr₀) hL hS.1]
    have hp : 0 < b t * ((r : ℝ) / b t ^ 2) ^ (-(M + 2)) := by positivity
    have hr₂ : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by push_cast; positivity
    refine (abs_sub _ _).trans ((add_le_add (covariance_size hw hp hS hr₂)
      (covariance_size hw hp hS hr₀)).trans_eq ?_)
    push_cast
    ring
  refine ⟨fun Ω _ P _ N hN s => differentiable hN hρ hw hd v s, hcov, ?_⟩
  obtain ⟨F, t₁, hF, h₁⟩ := hmom 2 (by norm_num)
  obtain ⟨J, t₂, hJ, h₂⟩ := hcov 1 zero_lt_one
  have hfd := fourth_pos d
  refine ⟨(2 * (F + fourth d) + J) / (d : ℝ) ^ 2, max t₀ (max t₁ t₂), by positivity, ?_⟩
  intro Ω _ P _ N hN hT t ht
  obtain ⟨hB, -⟩ := hb t ((le_max_left ..).trans ht)
  have hB' := zero_lt_one.trans_le hB
  have ht2 : (t : Time) ≤ 2 * (t : Time) := by
    rw [two_mul]; exact le_add_of_nonneg_right bot_le
  have h₁ := h₁ Ω P N hN hT t ((le_max_left ..).trans ((le_max_right ..).trans ht)) t ht2 0
  have h₂ := h₂ Ω P N hN hT t ((le_max_right ..).trans ((le_max_right ..).trans ht))
  obtain ⟨g, hg⟩ := exists_reads hN hρ v (t : Time)
  have hS : Second (P.prod ν) g F (b t) := by
    refine ⟨gain_L2 (ν := ν) hN hρ hw hg, ?_⟩
    have h := h₁.2.2
    simp only [Real.rpow_two, sq_abs] at h
    rw [← integral_prod_swap] at h
    refine (integral_congr_ae ?_).trans_le h
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hN).2] with w hn
    rw [show w = (w.1, w.2) from rfl, hg.eq _ _ hn]
    rfl
  refine ceiling_upper (K := slabGainCov ρ v ν P N t) (by exact_mod_cast hd : 0 < (d : ℝ))
    (by positivity) hJ hB (fun r hr => ?_) h₂
  rw [cov_swap hg (depth_and_good hN).2]
  exact covariance_size hw hB' hS ((by positivity : (0 : ℝ) < b t ^ 2).trans_le hr)

end TetrominoDeposition.Sh
