/- Le Chen. B2–B4, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.CrudeCount
public import TetrominoDeposition.Sh.CutMass.CrudeMass
public import TetrominoDeposition.Sh.CutMass.CrudeTail

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

open Search

/-- Square. B1 gives measurability of the mass and X3 controls the weight at every interior cut. -/
theorem crude (hr : AnchorRightSite.{u}) (hx : AnchorVacancyBounds) : Crude.{u} := by
  intro g S _ hs C₀ c₀ hC _ p hp
  obtain ⟨n,hn,hstart⟩ := starts (c₀ := c₀) hs hC
  obtain ⟨C,hC',hb⟩ := Polynomial.of_tails.{u} hp
  refine ⟨C,n,hC',hn,?_⟩
  intro Ω _ P _ N hN d hnd hd
  have hf := hstart d hnd hd
  have ht := hd.1.trans hd.2.1
  have htpos := zero_lt_one.trans_le ht
  constructor
  · intro D _
    refine hb P _ _ (by positivity) (Polynomial.count_meas hN d D) ?_
    intro y hy
    refine Polynomial.transfer hN ht hy ?_
    intro R hR htR ω hm h
    refine (Polynomial.count_le hm h htR (ht.trans htR) hf D).trans ?_
    rw [hR]
    have hl : (1+y)^2 ≤ (1+y)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc
      _ = 4000000 * (d.T:ℝ)^2 * (1+y)^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (by norm_num : (4000000:ℝ) ≤ 10^12) (sq_nonneg _)) hl (sq_nonneg _) (by positivity)
  · refine hb P _ _ (by positivity) (mass_meas hr hN hd MeasurableSet.univ) ?_
    intro y hy
    refine Polynomial.transfer hN ht hy ?_
    intro R hR htR ω hm h
    refine (Polynomial.mass_le hx hd hm h htR hf).trans ?_
    rw [hR]
    calc
      _ = 16000000000 * (d.T:ℝ)^4 * (1+y)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num : (16000000000:ℝ) ≤ 10^12) (by positivity)) (by positivity)

end TetrominoDeposition.Sh.Cuts.Parts
