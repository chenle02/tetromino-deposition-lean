/- Le Chen. V.3. Close disjoint paths in one square field. Book, Chapters 16 and 20. The
subdivision is chosen before the two sampled copies are introduced. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Failures
public import TetrominoDeposition.Sh.AnchorClose.Floor
public import TetrominoDeposition.Sh.AnchorClose.Pullback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal

namespace TetrominoDeposition.Sh
open Shells Shells.Interior SquareClose

universe u

theorem anchorCloseFromInputs : AnchorCloseFromInputs.{u} := by
  intro hv hmid g S hg hs K δ w hK hδ hw
  have hK' := zero_le_one.trans hK
  have hd : 0 < δ/4 := by positivity
  obtain ⟨L,r,hL,hr,hu⟩ := supply hv hg hs hK'
  obtain ⟨H,hH,hf⟩ := floor_bound hv hg hs hK' hd
  obtain ⟨h,b,hh,hb,ht⟩ := hit_bound hmid hg hs hK' (by positivity : 0 < 4*(K+L))
  obtain ⟨m,⟨x₀,hx₀,hm⟩,hm₀,he⟩ := ((margins hs hK' hH hh hb).and
    ((eventually_gt_atTop (0:ℕ)).and ((twin_rate_small K).eventually (gt_mem_nhds hd)))).exists
  have hm' : (0:ℝ) < m := by positivity
  have hlim : Tendsto (fun T : ℝ => T/m) atTop atTop := tendsto_id.atTop_div_const hm'
  let x := min x₀ w
  have hx : x ∈ Ioc (0:ℝ) x₀ := ⟨lt_min hx₀ hw,min_le_left _ _⟩
  refine ⟨x,hx.1,min_le_right _ _,?_⟩
  filter_upwards [hf,hlim.eventually ht,hlim.eventually (eventually_ge_atTop r),
    eventually_gt_atTop (0:ℝ)] with T h₁ h₂ h₃ hT
  intro a ha z Ω _ P _ N hN
  let D := world hN hs
  have hW := (Diameter.power_width_pos hs hT).le
  have hc : ComparePairs D.μ (g 0) := by
    rw [world_law]
    exact comparison (PanelBands.gridData hN) Cell.certificateComparison _
  have hshift : SpatialLaw D.μ := by
    rw [world_law]
    exact spatial_law (Anchor.full_marked hN)
  have bound : ∀ E, ReadsPair (fun Z => ∃ p q, SpacedPair (g 0) a (a+T)
      (K*S.W T) (K*S.B T) (x*S.W T) Z.1 Z.2 p q) E → (D.μ.prod D.μ).real E ≤ δ := by
    intro E hE
    have heq := mul_div_cancel₀ T hm'.ne'
    have h₄ := h₁ a hN
    rw [← heq] at h₄ hE
    have h₅ : a + m * (T / m) ≤ 0 := by rwa [heq]
    refine (failure_bound D hK' hL (hm x hx (T/m) (hr.trans h₃))
      h₄ (hu m hm₀ (T/m) h₃ a hN) (h₂ m a h₅ hN) hE).trans ?_
    linarith only [he]
  obtain ⟨A,hA,hbound⟩ := at_centre hT (mul_nonneg hK' hW)
    (mul_nonneg hx.1.le hW) hc hshift bound z
  obtain ⟨E,hE,he',hgood⟩ := pullback hN hs ha hA hbound
  refine ⟨E,hE,he',?_⟩
  rintro ω hω hn p q ⟨hp,hi,hd⟩ ⟨hq,hj,hf⟩ hclose hapart
  exact hgood ω hω hn ⟨p,q,hp,hi,hd,hq,hj,hf,hapart,hclose⟩

end TetrominoDeposition.Sh
