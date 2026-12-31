/-
Le Chen. Superadditivity of the flat mean and subadditivity of expected shortfall. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FlatJoinLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {p r : ℝ}

lemma flat_mean_add (h : LineInput.{v}) (hk : X.KernelInput) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    X.mean p 0 + X.mean r 0 ≤ X.mean (p+r) 0 := by
  obtain ⟨U,V,hu,hv,_,hs⟩ := flat_join h hk hp hr
  have hi := hu.integrable_iff.mpr (X.score_integrable h 0 p 0 0)
  have hj := hv.integrable_iff.mpr (X.score_integrable h 0 r 0 0)
  unfold mean
  rw [← hu.integral_eq,← hv.integral_eq,← integral_add hi hj]
  exact integral_mono_ae (hi.add hj) (X.score_integrable h 0 (p+r) 0 0) hs

lemma flat_shortfall_integrable (X : Diagram Ω) (h : LineInput.{v}) (p : ℝ) :
    Integrable (X.shortfall 0 p) X.law :=
  ((integrable_const (p*X.speed 0)).sub (X.score_integrable h 0 p 0 0)).pos_part

lemma flat_shortfall_add (h : LineInput.{v}) (hk : X.KernelInput) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    (∫ ω, X.shortfall 0 (p+r) ω ∂X.law) ≤
      (∫ ω, X.shortfall 0 p ω ∂X.law) + (∫ ω, X.shortfall 0 r ω ∂X.law) := by
  obtain ⟨U,V,hu,hv,_,hs⟩ := flat_join h hk hp hr
  let f (p x : ℝ) := max (p*X.speed 0 - x) 0
  have hm (p : ℝ) : Measurable (f p) :=
    (measurable_const.sub measurable_id).max measurable_const
  have hl₁ := hu.comp (hm p)
  have hl₂ := hv.comp (hm r)
  have hi := hl₁.integrable_iff.mpr (X.flat_shortfall_integrable h p)
  have hj := hl₂.integrable_iff.mpr (X.flat_shortfall_integrable h r)
  refine le_trans (integral_mono_ae (X.flat_shortfall_integrable h (p+r)) (hi.add hj) ?_) ?_
  · filter_upwards [hs] with ω hω
    change max ((p+r)*X.speed 0 - X.score 0 (p+r) 0 0 ω) 0 ≤
      max (p*X.speed 0 - U ω) 0 + max (r*X.speed 0 - V ω) 0
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    exact le_trans (by linarith only [hω])
      (add_le_add (le_max_left (p*X.speed 0 - U ω) 0) (le_max_left (r*X.speed 0 - V ω) 0))
  rw [integral_add' hi hj,hl₁.integral_eq,hl₂.integral_eq]
  exact le_rfl

end TetrominoDeposition.Ages.Diagram
