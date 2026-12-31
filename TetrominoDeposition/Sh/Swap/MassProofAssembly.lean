/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofEstimate
public import TetrominoDeposition.Sh.Swap.Creation

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Supply

theorem assembly : Assembly.{u} := by
  intro ha hb hc hcut hv hsup g S hs hp
  obtain ⟨c,b,hr,hsetup⟩ := hsup g S hs hp
  have main : ∀ ρ ζ a : ℝ, Range S c ρ ζ a →
      Estimate.{u} S b ρ ζ a ∧
      ∃ M B, Setup S b ρ ζ a M B ∧ B.FirstSuccess M ∧ B.Creation M := by
    intro ρ ζ a h
    obtain ⟨M,B,hB,hm⟩ := hsetup ρ ζ a h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,hM,hg,hU⟩ := hB
    have hρ : B.ρ ∈ Ioo 0 (1/2) := ⟨h.1.1,(lt_min_iff.mp h.1.2).1⟩
    have hcr := Setting.creation hp hM hg hU hr.2.1 hρ h.2.1 hm
    exact ⟨Restore.estimate ha hb hc hcut hv hs hp hr h hM hg hU hcr,
      M,B,⟨rfl,rfl,rfl,rfl,rfl,hM,hg,hU⟩,
      firstStops M B g hM hp hg hr.2.1 hρ h.2.1 h.2.2 hU.1,hcr⟩
  have h := Restore.special_range hp hr.1
  exact ⟨c,b,hr,main,h,(main _ _ _ h).1⟩

end Supply

end TetrominoDeposition.Sh.Swap
