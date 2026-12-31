/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Tracking
public import TetrominoDeposition.Sh.Refill.Regular
public import TetrominoDeposition.Sh.Refill.OneWidth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

theorem supply (hl : AnchorVacancyLaws.{u}) (h : AnchorCutMass.{u})
    (hi : AnchorShells.{u}) (ha : AnchorCount.{u}) (hv : AnchorInterior.{u}) :
    AnchorRefill.{u} := by
  intro g S hg hs ρ ζ b₀ hr _ hz hb hp
  obtain ⟨_,_,C,_,hc⟩ := h g S hg hs 4 (1/4) (by norm_num) (by norm_num)
  obtain ⟨b,_,_,hm⟩ := hc C le_rfl
  obtain ⟨ho,hf⟩ := hi g S hg hs ρ hr
  have hR := regular_radii (ζ := ζ) hs hr (by linarith [hr.2]) hb ho hf
  have hP := Box.replacement (ζ := ζ) hs hr b₀
  refine ⟨hR,hP,two_widths hs hl hm hp (one_width hr hR hP fun s he => ?_)⟩
  exact Watch.monitor s hs hr hz b₀ ha (he.symm ▸ ha.2 g S hg hs) (hv g S hg hs)

end TetrominoDeposition.Sh.Refill

namespace TetrominoDeposition.Sh

universe u

theorem anchorRefill (hl : AnchorVacancyLaws.{u}) (h : AnchorCutMass.{u})
    (hi : AnchorShells.{u}) (ha : AnchorCount.{u}) (hv : AnchorInterior.{u}) :
    AnchorRefill.{u} := Refill.supply hl h hi ha hv

end TetrominoDeposition.Sh
