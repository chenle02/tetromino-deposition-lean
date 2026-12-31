/-
Le Chen. Two disjoint paths staying close throughout the slab. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CloseShift
public import TetrominoDeposition.Shells.Interior.TwinFailures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The close-pair estimate uses the ordinary spacing transfer and
the separation estimate for two independent midpoint sets. -/
lemma close_limit (D : Data Ω) (hs : Separation D.μ D.S) (hc : SpacingTransfer D.μ D.v)
    (hq : Quiet D) (hp : SpatialLaw D.μ) : CloseLimit D.μ D.S D.v := by
  intro K hK δ hδ
  have hK' := zero_le_one.trans hK
  have hd : 0 < δ/4 := by positivity
  obtain ⟨L,r,hL,hr,hu⟩ := twin_supply D hK'
  obtain ⟨H,hH,hf⟩ := twin_floor D hK' hd
  obtain ⟨h,b,hh,hb,ht⟩ := twin_bound D hK' (by positivity : 0 < 4*(K+L)) hs
  obtain ⟨m,⟨x₀,hx₀,hm⟩,hm₀,he⟩ := ((twin_margins D hK' hH hh hb).and
    ((eventually_gt_atTop (0:ℕ)).and ((twin_rate_small K).eventually (gt_mem_nhds hd)))).exists
  have hm' : (0:ℝ) < m := by positivity
  have hg : Tendsto (fun T : ℝ => T/m) atTop atTop := tendsto_id.atTop_div_const hm'
  refine ⟨x₀,hx₀,?_⟩
  intro x hx
  filter_upwards [hf,hg.eventually ht,hg.eventually (eventually_ge_atTop r),
    eventually_gt_atTop (0:ℝ)] with T h₁ h₂ h₃ hT
  intro a y
  have hW := (Diameter.power_width_pos D.physical hT).le
  refine close_at_zero hT (mul_nonneg hK' hW) (mul_nonneg hx.1.le hW) hc hp ?_ y
  intro E hE
  have heq := mul_div_cancel₀ T hm'.ne'
  have h₄ := h₁ a
  rw [← heq] at h₄ hE
  refine (twin_failure_bound D hK' hL (hm x hx (T/m) (hr.trans h₃)) hq
    h₄ (hu m hm₀ (T/m) h₃ a) (h₂ m a) hE).trans ?_
  linarith only [he]

end TetrominoDeposition.Shells.Interior
