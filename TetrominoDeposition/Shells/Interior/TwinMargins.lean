/-
Le Chen. Choose enough panels for both losses and the common spatial tolerance. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinBound
public import TetrominoDeposition.Shells.Interior.TwinFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

structure TwinFit (K H h b x : ℝ) (m : ℕ) (t : ℝ) : Prop where
  panels : 0 < m
  pos : 0 < t
  slack : 0 < b
  width : D.W (m*t) ≤ m*D.W t
  height : K*D.B (m*t) ≤ K*m*D.B t
  losses : K*D.B (m*t) + H*D.B (m*t) ≤ m/8*(b*D.B t)
  start : x*D.W (m*t) ≤ D.W t
  near : x*D.W (m*t) ≤ h*D.W t

lemma twin_margins {K H h b : ℝ} (hK : 0 ≤ K) (hH : 0 < H) (hh : 0 < h) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, ∃ x₀ : ℝ, 0 < x₀ ∧
      ∀ x ∈ Ioc (0:ℝ) x₀, ∀ t, D.S.t₀ ≤ t → TwinFit D K H h b x m t := by
  have hs : ∀ᶠ m : ℕ in atTop, (8*(K+H)/b)^2 ≤ (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with m hm hm₀
  have hm' : (0:ℝ) < m := by positivity
  refine ⟨min 1 h / (m:ℝ),by positivity,?_⟩
  intro x hx t ht
  have ht₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans ht)
  have ht' := le_mul_of_one_le_left ht₀.le (Nat.one_le_cast.mpr hm₀)
  have hu := Diameter.power_width_linear D.physical ht ht'
  have hv := (D.physical.ratios t _ ht ht').2.2
  rw [mul_div_cancel_right₀ _ ht₀.ne'] at hu hv
  have hB := D.physical.pos t ht₀
  have hW := Diameter.power_width_pos D.physical ht₀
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

end TetrominoDeposition.Shells.Interior
