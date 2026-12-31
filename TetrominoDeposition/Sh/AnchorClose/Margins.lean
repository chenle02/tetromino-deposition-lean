/- Le Chen. V.3. Choose the panel count and distance before the clock realization. Book,
Chapters 16 and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.World
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

structure Fit (S : Scales) (K H h b x : ℝ) (m : ℕ) (t : ℝ) : Prop where
  panels : 0 < m
  pos : 0 < t
  slack : 0 < b
  width : S.W (m*t) ≤ m*S.W t
  height : K*S.B (m*t) ≤ K*m*S.B t
  losses : K*S.B (m*t) + H*S.B (m*t) ≤ m/8*(b*S.B t)
  start : x*S.W (m*t) ≤ S.W t
  near : x*S.W (m*t) ≤ h*S.W t

lemma margins {S : Scales} {g : ℝ → ℝ} (phys : S.Physical g) {K H h b : ℝ}
    (hK : 0 ≤ K) (hH : 0 < H) (hh : 0 < h) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, ∃ x₀ : ℝ, 0 < x₀ ∧
      ∀ x ∈ Ioc (0:ℝ) x₀, ∀ t, S.t₀ ≤ t → Fit S K H h b x m t := by
  have hs : ∀ᶠ m : ℕ in atTop, (8*(K+H)/b)^2 ≤ (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with m hm hm₀
  have hm' : (0:ℝ) < m := by positivity
  refine ⟨min 1 h / (m:ℝ),by positivity,?_⟩
  intro x hx t ht
  have ht₀ := zero_lt_one.trans_le (phys.t₀_ge.trans ht)
  have ht' := le_mul_of_one_le_left ht₀.le (Nat.one_le_cast.mpr hm₀)
  have hu := Diameter.power_width_linear phys ht ht'
  have hv := (phys.ratios t _ ht ht').2.2
  rw [mul_div_cancel_right₀ _ ht₀.ne'] at hu hv
  have hB := phys.pos t ht₀
  have hW := Diameter.power_width_pos phys ht₀
  have hs' := (div_le_iff₀ hB).mp hv
  have hw := mul_le_mul_of_nonneg_left hu hx.1.le
  rw [← mul_assoc] at hw
  have hx' := (le_div_iff₀ hm').mp hx.2
  refine ⟨hm₀,ht₀,hb,hu,?_,?_,?_,?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hs'.trans (mul_le_mul_of_nonneg_right ?_ hB.le)) hK
    exact Real.sqrt_le_self_iff.mpr (.inr (Nat.one_le_cast.mpr hm₀))
  · rw [← add_mul]
    have hh' : 8*(K+H) ≤ Real.sqrt m*b :=
      (div_le_iff₀ hb).mp ((Real.le_sqrt (by positivity) hm'.le).mpr hm)
    have hh'' := mul_le_mul_of_nonneg_right hh' (Real.sqrt_nonneg (m:ℝ))
    rw [mul_right_comm (Real.sqrt _) b,← sq,Real.sq_sqrt hm'.le] at hh''
    refine (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ K+H)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hh'' hB.le]
  · exact hw.trans (mul_le_of_le_one_left hW.le (hx'.trans (min_le_left _ _)))
  · exact hw.trans (mul_le_mul_of_nonneg_right (hx'.trans (min_le_right _ _)) hW.le)

end TetrominoDeposition.Sh.SquareClose
