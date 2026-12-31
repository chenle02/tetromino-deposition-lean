/- Le Chen. V.2. Choose every cutoff before the list, clock space and path. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Costs.Shape
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

open Shells.Diameter

structure Ready (S : Scales) (F : Shells.Variables.Shape)
    (α D β ε C p L K : ℝ) (k : ℕ) (T : ℝ) : Prop where
  big : S.t₀ ≤ T
  tail : 1 ≤ α * Real.log T
  logs : 1 ≤ ell α D β T
  scale : S.t₀ ≤ T^β
  short : T^β ≤ T
  window : 1 ≤ T^(D+1)
  start : T^D ≤ T^(D+1) * S.W T / 2
  move : C * ell α D β T ^ p ≤ T^(D+1) / 2
  motion : C * ell α D β T ^ L ≤ T^β
  error : K * ell α D β T ^ k ≤ T^β
  cone : ∀ h : ℝ, T^β ≤ h → C * S.W h * ell α D β T ^ p ≤ F.q * h
  shape : ∀ h : ℝ, T^β ≤ h → ∀ x, |x| ≤ F.q * h →
    F.Φ h x ≤ F.C * S.B h * (1 + |x| / S.W h)^F.m
  budget : (1+1/8)*F.C*(1+C*ell α D β T^p)^F.m + K*ell α D β T^k + 1 ≤ T^ε

variable {S : Scales} {g : ℝ → ℝ} {F : Shells.Variables.Shape}
  {α D β ε C p L K B₀ T h : ℝ} {k : ℕ}

lemma ready (hs : S.Physical g) (hf : F.Valid S g B₀)
    (hα : 0 < α) (hD : 1 ≤ D) (hβ : 0 < β) (hb : β ≤ 1)
    (hC : 0 < C) (hp : 0 ≤ p) (hL : 0 ≤ L) (hK : 0 < K) (he : 0 < ε) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, Ready S F α D β ε C p L K k T := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 hf.polynomial
  have hd : 0 < D+1 := by linarith
  filter_upwards [eventually_ge_atTop S.t₀,logs hα hD hβ,
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop S.t₀),
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop t),
    start_room hs D,absorb hα hD hβ (show 0 < 2*C by positivity) hp hd,
    absorb hα hD hβ hC hL hβ,absorb hα hD hβ hK (Nat.cast_nonneg k) hβ,
    in_cone hs hf hα hD hβ hC hp,budget hf hα hD hβ hC hp hK k he]
    with T hT hy ht₀ ht' hw hm hu hk hc hr
  rw [Real.rpow_natCast] at hk
  have ht₁ := hs.t₀_ge.trans hT
  exact ⟨hT,hy.1,hy.2.1,ht₀,Real.rpow_le_self_of_one_le ht₁ hb,
    Real.one_le_rpow ht₁ hd.le,hw,by linarith only [hm],hu,hk,hc,
    fun _ hh => ht _ (ht'.trans hh),hr⟩

lemma allowance (hs : S.Physical g) (hr : Ready S F α D β ε C p L K k T)
    (hh : T^β ≤ h) (i j : ℤ) (hi : |(i:ℝ)| ≤ T^(D+1)*S.W T) :
    Interior.allowance S T 0 (α*Real.log T) h i j ∈ Icc 0 (ell α D β T) := by
  have ht := zero_lt_one.trans_le (hs.t₀_ge.trans hr.big)
  have hw := power_width_pos hs ht
  have hu := zero_lt_one.trans_le (hs.t₀_ge.trans hr.scale)
  have hl := hu.trans_le hh
  have hm := div_nonneg (le_min (abs_nonneg (i:ℝ)) (abs_nonneg (j:ℝ))) hw.le
  have hn := div_nonneg ht.le hl.le
  have h₁ := div_le_div_of_nonneg_left ht.le hu hh
  have h₂ := (div_le_iff₀ hw).mpr ((min_le_left _ |(j:ℝ)|).trans hi)
  unfold Interior.allowance ell
  rw [Scales.errW,max_eq_right hr.big,max_eq_right ((hs.t₀_ge.trans hr.scale).trans hh),
    sub_zero,sub_zero]
  constructor
  · exact add_nonneg (add_nonneg (zero_le_one.trans hr.tail) (Real.log_nonneg (by linarith)))
      (Real.log_nonneg (by linarith))
  · exact add_le_add (add_le_add le_rfl (Real.log_le_log (by linarith only [hn])
      (add_le_add_right h₁ _))) (Real.log_le_log (by linarith only [hm]) (add_le_add_right h₂ _))

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs
