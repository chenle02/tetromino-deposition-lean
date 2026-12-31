/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofSpatial
public import TetrominoDeposition.Sh.Swap.MassProofBound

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

namespace Restore

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Cuts.Data} {L : ℝ}

lemma row {ρ C H A B D F R S : ℝ} {E : Set Ω} (hv : AnchorVacancyLaws.{u})
    (hn : Clocks P N) (ht : 0 < d.T) (hs : Separated d.A d.right) (hl : 0 < L)
    (hc : C * d.T ≤ d.n ^ (4:ℝ)) (hw : ∀ ω ∈ E, d.WitnessEvent (N ω) C H)
    (h₀ : Cuts.Bound P (fun ω => d.mass (N ω) univ) 1 S)
    (h₁ : Cuts.Bound P (fun ω => d.mass (N ω) (front d ρ)) 1 A)
    (h₂ : Cuts.Bound P (fun ω => d.mass (N ω) (back d)) 1 B)
    (h₃ : Cuts.Bound P (fun ω => d.loss (N ω) L) 1 D)
    (h₄ : Cuts.Bound P (Eᶜ.indicator fun ω => d.mass (N ω) univ) 1 F)
    (hr : A + B + D + F ≤ R) :
    Supply.Row (entry P N d L (bulk d.n d.T ρ)) S R := by
  obtain ⟨hx,hy,hc'⟩ := integrals hv hn ht hs hl
  obtain ⟨hu,hv',hux,hvy,e₁,e₂,ik⟩ := entries hv hn ht hs hl (bulk d.n d.T ρ)
  obtain ⟨i₀,a₀⟩ := first_bound h₀
  obtain ⟨i₁,a₁⟩ := first_bound h₁
  obtain ⟨i₂,a₂⟩ := first_bound h₂
  obtain ⟨i₃,a₃⟩ := first_bound h₃
  obtain ⟨i₄,a₄⟩ := first_bound h₄
  refine ⟨hu,hv',hux,hvy,e₁.trans_le a₀,?_⟩
  have h := integral_mono_ae (i₀.sub ik) (((i₁.add i₂).add i₃).add i₄)
    (show ∀ᵐ ω ∂P, _ from by
      filter_upwards [(depth_and_good hn).2,hx.prod_left_ae,hy.prod_left_ae,hc'.prod_left_ae]
        with ω hm ix iy ic
      have hh := spatial (ρ := ρ) (E := E) (ω := ω) hv ht hs hl hm (hw ω) hc (ix.add iy) (ix.sub ic) ic iy
      simp only [Pi.sub_apply,Pi.add_apply,indicator] at hh ⊢
      exact hh)
  rw [integral_sub' i₀ ik,integral_add' ((i₁.add i₂).add i₃) i₄,integral_add' (i₁.add i₂) i₃,
    integral_add' i₁ i₂] at h
  have hh := h.trans ((add_le_add (add_le_add (add_le_add a₁ a₂) a₃) a₄).trans hr)
  rw [sub_add_sub_comm, e₁, e₂]
  exact hh

end Restore

end TetrominoDeposition.Sh.Swap
