/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ExitBounds
public import TetrominoDeposition.Shells.Interior.ExitAllowance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ D d ε E q : ℝ}

lemma exit_div {n : ℕ} (hn : 0 < n) :
    Tendsto (fun T : ℝ => T/n) atTop atTop := by
  exact tendsto_id.atTop_div_const (by positivity)

lemma exit_ratio (h : S.Physical v) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, S.t₀ ≤ T/n → A ≤ S.B T/S.B (T/n) := by
  have ht := (tendsto_rpow_atTop h.a_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (A*S.R))]
    with n hn hr
  intro T hT
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := zero_lt_one.trans_le (h.t₀_ge.trans hT)
  have ht' : 0 < T := by
    have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp hl
    simpa only [zero_mul] using hh
  have hp := (h.ratios _ _ hT (div_le_self ht'.le hn')).1
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ ht'.ne'] at hp
  exact le_trans ((le_div_iff₀ (zero_lt_one.trans_le h.R_ge)).mpr hr) hp

/-- The velocity of a displacement of order W(T) in a fixed fraction
of the full duration tends to zero. -/
lemma exit_cone (h : S.Physical v) (hD : 0 < D) (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ T : ℝ in atTop, 2*D*S.W T ≤ q*(T/n) := by
  have h₀ := zero_lt_one.trans_le h.t₀_ge
  have hu := tendsto_rpow_atTop (show 0 < 1-2*S.b by linarith [h.b_lt])
  have ht : Tendsto (fun T : ℝ => T/S.t₀) atTop atTop := tendsto_id.atTop_div_const h₀
  have hm := (hu.comp ht).eventually
    (eventually_ge_atTop (2*D*S.R^2*S.W S.t₀*n/(q*S.t₀)))
  filter_upwards [eventually_ge_atTop S.t₀,hm] with T hT hM
  have hT' := h₀.trans_le hT
  have hv := div_pos hT' h₀
  have hw := power_width_strict h le_rfl ((one_le_div h₀).mpr hT)
  rw [div_mul_cancel₀ _ h₀.ne'] at hw
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*D)).trans ?_
  have ha := (div_le_iff₀ (mul_pos hq h₀)).mp hM
  change 2*D*S.R^2*S.W S.t₀*n ≤ (T/S.t₀)^(1-2*S.b)*(q*S.t₀) at ha
  have hb := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hv.le (2*S.b))
  rw [mul_right_comm _ (q*S.t₀),← Real.rpow_add hv, sub_add_cancel,
    Real.rpow_one,div_mul_eq_mul_div, mul_div_assoc] at hb
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < n)]
  convert hb using 1
  · ring
  field_simp

end TetrominoDeposition.Shells.Interior
