/-
Le Chen. Shrinking the envelope while retaining a positive fraction of the width. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSetup
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap ε r t S ρ : ℝ}

lemma steer_shrink (G : X.GapSetup ν cap) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s t : ℝ, 1 ≤ s → R*s ≤ t →
      ∀ m : ℝ, m ≤ max (G.K*G.K) G.D →
        m*X.envelope 0 (1/8) s ≤ ε*X.envelope 0 (1/8) t := by
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually
      (eventually_ge_atTop (max (G.K*G.K) G.D / ε)))).exists
  refine ⟨R,hR,?_⟩
  intro s t hs ht m hm
  have hs' := zero_lt_one.trans_le hs
  have hst := (le_mul_of_one_le_left hs'.le hR).trans ht
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hR) ((le_div_iff₀ hs').mpr ht)
    (by norm_num : (0:ℝ) ≤ 1/8)
  have hbound := (le_div_iff₀ (G.B_pos hs)).mp (hpow.trans (G.ratios s hs t hst).1)
  have hcoef := hm.trans ((div_le_iff₀' he).mp hR')
  refine (mul_le_mul_of_nonneg_right hcoef (G.B_pos hs).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound he.le

lemma steer_width (G : X.GapSetup ν cap) (hr : 1 ≤ r) (hS : 1 ≤ S) (ht : S*r = t)
    (hρ : 0 < ρ) (hsmall : ρ ≤ 1/(G.L*S)) :
    ρ*X.width 0 (1/8) cap t ≤ X.width 0 (1/8) cap r := by
  have hr' := zero_lt_one.trans_le hr
  have hrt := (le_mul_of_one_le_left hr'.le hS).trans_eq ht
  have hw := (G.ratios r hr t hrt).2.2.2.1
  rw [← (eq_div_iff hr'.ne').mpr ht] at hw
  have hh := (div_le_iff₀ (G.W_pos hr)).mp hw
  refine (mul_le_mul_of_nonneg_left hh hρ.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (G.W_pos hr).le
    ((le_div_iff₀ (mul_pos G.hL (zero_lt_one.trans_le hS))).mp hsmall)

end TetrominoDeposition.Ages.Diagram.GapSetup
