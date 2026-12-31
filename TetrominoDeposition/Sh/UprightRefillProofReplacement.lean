/-
Le Chen. T:sh-order, I13 R3. L:sh-i13. Replacing the middle. Adapted from
Sh.Refill.Replacement (SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofEncounter
public import TetrominoDeposition.Shells.Variables.ScaleRatios
public import TetrominoDeposition.Shells.Variables.Counting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

open Asymptotics

variable {S : Scales} {g : ℝ → ℝ} {ρ ζ : ℝ}

/-- The cap is at most the ordinary score scale even at the smallest radius. -/
lemma slack_scale (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2)) (b : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ j ∈ scales ρ n, S.t₀ ≤ radius j ∧ cap b n ≤ S.B (radius j) := by
  let D := S.R * (3*S.t₀)^S.a
  have h₀ := hs.t₀_pos
  have h₁ := hs.R_pos
  have h₂ := hs.pos _ h₀
  have hD : 0 < D := by unfold D; positivity
  have ht : Tendsto (fun n : ℝ => 2+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h := ((isLittleO_log_rpow_rpow_atTop b (half_pos hs.a_pos)).comp_tendsto ht).bound
    (show 0 < S.B S.t₀ / D by positivity)
  filter_upwards [h,eventually_ge_atTop 1,(tendsto_rpow_atTop
    (show 0 < (1/2:ℝ) by norm_num)).eventually_ge_atTop S.t₀] with n hn h1 hk
  intro j hj
  have hl := ((Variables.mem_indices (d := 1-ρ/2) (e := 1-ρ/4)
    (by linarith [hρ.2]) (by linarith [hρ.1]) h1 j).mp hj).1
  have hr := (Real.rpow_le_rpow_of_exponent_le h1 (show 1/2 ≤ 1-ρ/2 by linarith [hρ.2])).trans hl
  have ht' := hk.trans hr
  have hn' := zero_lt_one.trans_le h1
  have hj' := h₀.trans_le ht'
  have hlog : 0 ≤ Real.log (2+n) := Real.log_nonneg (by linarith)
  simp only [Function.comp,Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (Real.rpow_nonneg hlog _),abs_of_nonneg (by positivity)] at hn
  have hlow := hs.lowerRatio le_rfl ht'
  have hm : (2+n)^(1/2:ℝ) ≤ 3 * radius j := by
    calc _ ≤ (9*n)^(1/2:ℝ) := by gcongr; linarith
         _ = 3 * n^(1/2:ℝ) := by
           rw [Real.mul_rpow (by norm_num) hn'.le,← Real.sqrt_eq_rpow]
           rw [show Real.sqrt 9 = 3 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
         _ ≤ _ := by gcongr
  refine ⟨ht',hn.trans ?_⟩
  have he : (2+n)^(S.a/2) ≤ (3*S.t₀)^S.a * (radius j/S.t₀)^S.a := by
    rw [show S.a/2 = 1/2*S.a by ring,Real.rpow_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),show 3*S.t₀*(radius j/S.t₀) =
        3*radius j by field_simp]
    exact Real.rpow_le_rpow (by positivity) hm hs.a_pos.le
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  unfold D
  linarith [mul_le_mul_of_nonneg_left he h₂.le,
    mul_le_mul_of_nonneg_left hlow (show 0 ≤ (3*S.t₀)^S.a by positivity)]

def target (C₁ C₂ C₃ : ℝ) := max 10 (max (slack C₁ C₂ C₃) (max (C₁+1) C₃))

theorem replacement (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2)) (b : ℝ) :
    Replace S (g 0) ρ ζ b := by
  intro D₀ D C₁ C₂ C₃ _ hD h₁ h₂ h₃
  obtain ⟨k,hk⟩ := eventually_atTop.1 (slack_scale hs hρ b)
  let C := target C₁ C₂ C₃
  have hC : 10 ≤ C := le_max_left _ _
  have hC' : max (slack C₁ C₂ C₃) (max (C₁+1) C₃) ≤ C := le_max_right _ _
  obtain ⟨hc₁,hc₂,hc₃⟩ := (show slack C₁ C₂ C₃ ≤ C ∧ C₁+1 ≤ C ∧ C₃ ≤ C by
    simpa only [max_le_iff] using hC')
  refine ⟨C,loss C₁ C₂ C₃,C₃,max 1 k,hC,by unfold loss increase;linarith,
    by linarith,le_max_left _ _,?_⟩
  intro d hn _ m hm o _ _ p hw j hj Q δ ε ho hl f n _ hn' hp
  obtain ⟨ht,hcap⟩ := hk _ ((le_max_right _ _).trans hn) j hj
  have hr : 0 < Q.r := hs.t₀_pos.trans_le ht
  have hB : 0 < Q.B := hs.pos _ hr
  have hW : 0 < Q.W := hs.W_pos hr
  have hf := framed hr ho
  have ha := hn'.outside
  have href := references hm hn'.1.1 hf ha ho hw hcap hl
  have hr' : Q.r ≤ 6*Q.r := by linarith
  have hb : Q.B ≤ S.B (6*Q.r) := hs.mono (mem_Ioi.mpr hr) (mem_Ioi.mpr (hr.trans_le hr')) hr'
  have hw' : Q.W ≤ S.W (6*Q.r) := hs.W_mono hr hr'
  have hfit : S.W (6*Q.r) ≤ 6*Q.W := by
    have hi := hs.upperWidth (show S.t₀ ≤ Q.r from ht) hr'
    rwa [mul_div_cancel_right₀ _ hr.ne'] at hi
  have hcp : 0 < C := by linarith
  have hkeep := keep hm hn'.1 hf ha hB h₁ h₂ h₃ href hp
  refine ⟨encounter hf ho hw hD hW hcap hkeep hp ?_ ?_ ?_ ?_ hfit,hkeep⟩
  all_goals gcongr

end TetrominoDeposition.Sh.Upright.Refill.Box
