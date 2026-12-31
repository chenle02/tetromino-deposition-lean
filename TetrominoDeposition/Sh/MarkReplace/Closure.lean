/-
Le Chen. P:sh-chord A3, Chapter 20. The second projection of Sh.Link.RangesForJar. Adapted
from Cell/ResampleAndTranslateClosure.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Epoch

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell

open MarkReplace

/-- L:power-resample and L:power-translate, with all marks retained. -/
theorem markReplace.{w} : MarkReplace.{w} := by
  intro μ _ hμ Ω _ P _ N M hc o v a κ c ha hc' hκ hm
  obtain ⟨ρ,hρ,hr,J,hj,hj'⟩ := build_model hc
  have hv : v = centred (velocity ρ frames labels) o := by
    unfold v
    rw [velocity_model hc hr]
  rw [hv] at hm ⊢
  obtain ⟨C,hC,hh⟩ := comparison_epoch hμ hr o a κ c ha hc' hκ hm
  refine ⟨2*C+110,by linarith,?_⟩
  filter_upwards [hh] with B hb
  intro A R q
  filter_upwards [hb] with X hx
  intro T hT K ζ hK hz hz' H hk w r hw S W π D F
  have hk' : H.K ∈ markUsable ρ frames labels o H a q := usable_model (H:=H) hc hr hk
  have hd := hx T hT K ζ hK hz hz' hk' w r hw
  constructor
  · intro s hs i j hi hj₀ t N' M' hc₀ D' he
    obtain ⟨L,hl,hl'⟩ := onto_model hc₀ hr
    exact resample_estimate (U:=D) (V:=D') hr hd hs hi hj₀ hj hl hj' hl' he
  intro t s b d ht hu hU he k hk₀
  exact translate_estimate (D:=D) hr hd hj hj' ht hu hU he hk₀

end TetrominoDeposition.Sh.Link
