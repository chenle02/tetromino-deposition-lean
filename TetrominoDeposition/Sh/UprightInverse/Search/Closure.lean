/-
Le Chen. I9c, strict doubling on the real axis at all large ages. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Doubling
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
namespace TetrominoDeposition.Sh.Upright.Inverse
open Graphical

universe u

/-- The given scale is fixed before the clock realization. Use any realization
to run the finite search, and then retain only the deterministic dilation. -/
theorem strictDoubling : StrictDoubling.{u} := by
  intro hflat g B hg hB htail l D t₁ hl _ _ H
  obtain ⟨C,c,t₀,hC,hc,_,ht⟩ := htail
  obtain ⟨Ω,_,P,_,N,_,hmarks⟩ := Cell.bits_exist.{u} 1
  have hn := hmarks.1
  have hm : Search.MeanBound.{u} (g 0) := by
    intro X _ μ _ M hM t
    have h := (hg.2.2.2 X μ M hM).2 0
    exact ⟨h.1 t 0,h.2.1 t⟩
  have htails : Search.TailBounds P N (g 0) B C c t₀ := by
    intro t ht₀ z hz
    obtain ⟨hu,hd⟩ := ht Ω P N hn t ht₀ z hz
    refine ⟨hu,le_trans ?_ (hd t le_rfl)⟩
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [Cell.search_event hn] with ω hω hw
    change z * B t < (t:ℝ) * g 0 - score (3/4) (N ω) full 0 (Cell.initialWindow t) .output 0
    rw [← Search.run_eq_score hω.1]
    exact hw
  exact Search.doubling hn hC hc htails hflat hl H hm hB.2.2.2.1 hB.1 hB.2.2.1

end TetrominoDeposition.Sh.Upright.Inverse
