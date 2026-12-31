/-
Le Chen. I4a, following SQ1 Q4. Use the mean error of I3a for the preliminary envelope.
Book, Chapter 20. Adapted from Sh/Scales/Initialization.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.CommonLaw
public import TetrominoDeposition.Sh.UprightScales.HeightBounds
public import TetrominoDeposition.Shells.Selected.DeficitLinear

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical Cell

universe u

lemma regular_scales (hi : Inputs.{u}) {g : ℝ → ℝ} {L : Time → ℝ}
    {ν : Measure (Profile ℝ)} (hm : Model.{u} g L ν)
    {cap : ℝ} (hc : cap ∈ Ioc (0:ℝ) 1) : ∃ B h, Regular g L B h cap := by
  obtain ⟨S,ms,Q,hq,M,hM⟩ := clock_example.{u}
  obtain ⟨_,dev⟩ := hm.laws S Q M hM
  obtain ⟨γ,U,C,hγ,_,hu,hC,col⟩ := hi.2.2.2.1
  let K := 2 * C
  have hk : 0 < K := by unfold K; positivity
  have hl (r : Time) : 0 ≤ L r := by
    rw [← dev r]
    exact integral_nonneg fun _ => abs_nonneg _
  have hL (r : Time) (hr : 1 ≤ r) : L r ≤ K * Real.sqrt r := by
    obtain ⟨hi',hc'⟩ := col S Q M hM r hr 0 (by rw [abs_zero]; positivity)
    rw [← dev r]
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    rw [show K = 2 * C from rfl,mul_assoc,Real.sqrt_eq_rpow]
    exact (Shells.Selected.deficit_mad hi' ((r:ℝ)*Upright.Growth.speed Q M 0)).trans
      (mul_le_mul_of_nonneg_left (hc'.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr' (sub_le_self _ hγ.le)) hC.le)) zero_le_two)
  have he := envelope hm.lip hc.1 hl (fun t _ => local_bounded hk.le hL t)
  exact ⟨_,_,hc,he,1+K,by positivity,fun _ ht => height_upper hl hL he ht⟩

end TetrominoDeposition.Sh.UprightScales
