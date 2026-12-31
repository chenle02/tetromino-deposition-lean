/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCuts.Actual
public import TetrominoDeposition.Sh.PositiveCuts.Retain
public import TetrominoDeposition.Sh.PositiveCuts.Lift

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace TetrominoDeposition.Sh
open Shells Refill
universe u

theorem anchorPositiveCuts (h : AnchorCutMass.{u}) (hl : AnchorVacancyLaws.{u})
    (hsh : AnchorShells.{u}) : AnchorPositiveCuts.{u} := by
  intro g S hg hs c hc hd
  obtain ⟨_,_,C,_,hC⟩ := h g S hg hs 4 (1/4) (by norm_num) (by norm_num)
  obtain ⟨b,hb,hw,hm⟩ := hC C le_rfl
  refine ⟨b+1,by positivity,?_⟩
  intro b₀ h₀ ρ ζ hr hρ hz hz'
  have hρ' := (lt_min_iff.mp hρ).1
  have ht := (hsh g S hg hs ρ ⟨hr,hρ'⟩).1
  exact ⟨retain hs hl hw hm hc hd hb (by linarith) hr hρ hz hz',
    fun _ he => actual hs ⟨hr,hρ'⟩ (by linarith) (by linarith) ht he,
    Refill.lift hl hw hm hb (by linarith)⟩

end TetrominoDeposition.Sh
