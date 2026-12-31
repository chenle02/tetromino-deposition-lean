/-
Le Chen. Assemble the local estimates of P:sh-contacts.
-/
module

public import TetrominoDeposition.Sh.Tests.PartsTarget
import TetrominoDeposition.Cell.PowerRateChoice

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.AnchorTest

universe u

/-- Both power bounds concern the very same gain rate. -/
theorem with_upper {I : ℝ → ℝ} (h : RateFacts.{u} I) (h' : Cell.RateUpper I) :
    AnchorRate.{u} I := by
  obtain ⟨ha,hb,hc,hd,c,hc',lo⟩ := h
  obtain ⟨σ,C,hσ,hσ',hC,hi⟩ := h'
  have H : Cell.Rate.PowerBounds I σ c C :=
    fun b h₁ h₂ => ⟨lo b h₁ h₂,hi b h₁ h₂⟩
  exact ⟨ha,hb,hc,hd,⟨σ,c,C,hσ,hσ',hc',hC,H⟩,Cell.choiceFromBounds I σ c C hσ hc' hC H⟩

theorem fromParts : FromParts.{u} := by
  intro a b c d e f g h₀ h₁ h₃ h₅ hS hU
  let h : TestInputs.{u} := ⟨h₀,h₁,h₃,h₅,hS,hU⟩
  have spatial := b h (a h)
  have segment := c h spatial
  obtain ⟨I,hI⟩ := d h
  have rate := with_upper hI (e h segment I hI)
  exact ⟨spatial,segment,⟨I,rate,f h I rate⟩,g h segment⟩

end TetrominoDeposition.Sh.AnchorTest
