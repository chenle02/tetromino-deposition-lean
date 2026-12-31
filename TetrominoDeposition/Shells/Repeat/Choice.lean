/-
Le Chen. Proof. The speed, the charge and the length of the last piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Perspective
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter Topology

namespace TetrominoDeposition.Shells.Repeat

open Variables (Scales Shape)

variable {S : Scales} {F : Shape} {v : ℝ → ℝ} {B₀ : ℝ}

lemma width_pos (h : S.Physical v) {t : ℝ} (ht : 0 < t) : 0 < S.W t :=
  pow_pos (h.pos t ht) 2

/-- W_t = o(t), from the power bound with exponent b < 1/2. -/
lemma width_small (h : S.Physical v) : Tendsto (fun t => S.W t / t) atTop (𝓝 0) := by
  have h0 : 0 < S.t₀ := zero_lt_one.trans_le h.t₀_ge
  have hB := h.pos _ h0
  have hR : 0 < S.R := zero_lt_one.trans_le h.R_ge
  have he : 0 < 1 - 2*S.b := by linarith [h.b_lt]
  have lim : Tendsto (fun t : ℝ => (S.R*S.B S.t₀)^2/S.t₀ * (t/S.t₀)^(-(1-2*S.b))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop he).comp (tendsto_id.atTop_div_const h0)).const_mul
      ((S.R*S.B S.t₀)^2/S.t₀)
    simpa using this
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_nonneg (width_pos h ht).le ht.le
  · filter_upwards [eventually_ge_atTop S.t₀] with t ht
    have ht0 : 0 < t := h0.trans_le ht
    have hx : 0 < t/S.t₀ := div_pos ht0 h0
    have h1 : S.B t ≤ S.R * (t/S.t₀)^S.b * S.B S.t₀ :=
      (div_le_iff₀ hB).1 (h.ratios _ _ le_rfl ht).2.1
    have h2 : S.W t ≤ (S.R * (t/S.t₀)^S.b * S.B S.t₀)^2 :=
      pow_le_pow_left₀ (h.pos t ht0).le h1 2
    have h3 : (t/S.t₀)^(-(1-2*S.b)) = ((t/S.t₀)^S.b)^2 / (t/S.t₀) := by
      rw [show -(1-2*S.b) = S.b*2 - 1 by ring, Real.rpow_sub hx, Real.rpow_one,
        Real.rpow_mul hx.le]
      norm_num
    rw [h3]
    refine (div_le_div_of_nonneg_right h2 ht0.le).trans_eq ?_
    field_simp

/-- One time t with W_t at most qt bounds the cost at every speed above q. -/
lemma outside (f : F.Valid S v B₀) (h : S.Physical v) {q : ℝ} (hq : 0 < q) :
    ∃ β : ℝ, 0 < β ∧ ∀ w, q ≤ |w| → 4*β*(1+|w|) ≤ F.Φ 1 w := by
  obtain ⟨t, hlin, hsmall, ht⟩ :=
    (f.linear.and (((width_small h).eventually (gt_mem_nhds hq)).and (eventually_gt_atTop (0:ℝ)))).exists
  have hB := h.pos t ht
  have hw := width_pos h ht
  have hC : 0 < F.C := zero_lt_one.trans_le f.C_ge
  set c := S.B t / S.W t / F.C with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c*q/(4*(1+q)), by positivity, fun w hqw => ?_⟩
  have h1 : S.W t ≤ |w*t| := by
    rw [abs_mul, abs_of_pos ht]
    exact ((div_lt_iff₀ ht).1 hsmall).le.trans (mul_le_mul_of_nonneg_right hqw ht.le)
  have h2 := hlin (w*t) h1
  rw [f.at_ratio ht, mul_div_cancel_right₀ _ ht.ne', abs_mul, abs_of_pos ht] at h2
  have h3 : t * (c*|w|) ≤ t * F.Φ 1 w := by
    refine le_of_eq_of_le ?_ h2
    rw [hc]; field_simp
  refine le_trans ?_ (le_of_mul_le_mul_left h3 ht)
  have h4 : 4*(c*q/(4*(1+q)))*(1+|w|) = c*(q*(1+|w|)/(1+q)) := by field_simp
  rw [h4]
  refine mul_le_mul_of_nonneg_left ?_ hc0.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- With the speed q below half the cone, the last piece of length Akh pays
more than 6kh for any larger displacement, and a start of charge 5kh can be
joined inside the cone. -/
lemma choice (f : F.Valid S v B₀) (h : S.Physical v) :
    ∃ q β A : ℝ, 0 < q ∧ q < F.q/2 ∧ 0 < β ∧ 1 ≤ A ∧ 6 < 4*β*A ∧ q + 5/(β*A) < F.q ∧
      ∀ w, q ≤ |w| → 4*β*(1+|w|) ≤ F.Φ 1 w := by
  have hF := f.q_pos
  obtain ⟨β, hβ, hw⟩ := outside f h (q := F.q/4) (by positivity)
  refine ⟨F.q/4, β, 1 + 2/β + 10/(β*F.q), by positivity, by linarith, hβ, ?_, ?_, ?_, hw⟩
  · have : 0 ≤ 2/β + 10/(β*F.q) := by positivity
    linarith
  · have : 4*β*(1 + 2/β + 10/(β*F.q)) = 4*β + 8 + 40/F.q := by field_simp; ring
    have h0 : 0 < 40/F.q := by positivity
    linarith
  · have e : β*(1 + 2/β + 10/(β*F.q)) = β + 2 + 10/F.q := by field_simp
    rw [e]
    have h1 : 5/(β + 2 + 10/F.q) ≤ 5/(10/F.q) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h2 : 5/(10/F.q) = F.q/2 := by field_simp; norm_num
    linarith

end TetrominoDeposition.Shells.Repeat
