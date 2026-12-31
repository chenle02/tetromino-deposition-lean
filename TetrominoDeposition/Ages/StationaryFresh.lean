/-
Le Chen. A fresh suffix reproduces the comparison of the two flat ages. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryFreshReader
public import TetrominoDeposition.Ages.StationaryFreshLaw
public import TetrominoDeposition.Ages.GradientAverageLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {t s a H : ℝ}

lemma stationary_fresh_law (h : LineInput.{v}) (hk : X.KernelInput) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    IdentDistrib (fun z : Ω × Ω =>
      X.freshError t (repin (fun i => X.score 0 s 0 i z.1),z.2))
      (fun ω => |X.gradient 0 (s+t) 0 0 ω - X.gradient s t 0 0 ω|)
      (X.law.prod X.law) X.law := by
  obtain ⟨F,hF,h₀,h₁⟩ := fresh_error_reader h hk ht
  have hl := (fresh_profile_pair h hk ht hs).comp hF
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_).symm
    (hl.trans (IdentDistrib.of_ae_eq hl.aemeasurable_snd (h₁ s hs)))
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h₀] with z hz
  exact hz (repin (fun i => X.score 0 s 0 i z.1))

lemma stationary_fresh (h : LineInput.{v}) (hk : X.KernelInput) (hg : X.GradientInput a H)
    (ha : 0 < a) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let F := fun z : Ω × Ω => X.freshError t (repin (fun i => X.score 0 s 0 i z.1),z.2)
    Integrable F (X.law.prod X.law) ∧ (∫ z, F z ∂X.law.prod X.law) = X.ageDistance 0 (s+t) t := by
  have hl := stationary_fresh_law h hk ht hs
  have hi := (hg 0 (by simpa only [abs_zero] using ha.le)).1
  have hi₁ := (hi (s+t) (add_nonneg hs ht)).1
  have hi₂ := (X.gradient_time_law h 0 t hs).integrable_iff.mpr (hi t ht).1
  refine ⟨hl.integrable_iff.mpr (hi₁.sub hi₂).abs,?_⟩
  rw [ageDistance,add_sub_cancel_right]
  exact hl.integral_eq

end TetrominoDeposition.Ages.Diagram
