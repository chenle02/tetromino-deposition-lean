/-
Le Chen. The same passage reader computes both gradients in the comparison. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryFreshValue

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {t : ℝ}

lemma fresh_error_reader (h : LineInput.{v}) (hk : X.KernelInput) (ht : 0 ≤ t) :
    ∃ F : Profile ℝ × ClockField → ℝ, Measurable F ∧
      (∀ᵐ ω ∂X.law, ∀ P, F (P,X.piece 0 t ω) = X.freshError t (P,ω)) ∧
      ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂X.law,
        F (repin (fun i => X.score 0 s 0 i ω),X.piece s t ω) =
          |X.gradient 0 (s+t) 0 0 ω - X.gradient s t 0 0 ω| := by
  obtain ⟨f,hf,hr⟩ := fresh_value_reader hk ht
  let g := fun z : Profile ℝ × ClockField => f 1 z - f 0 z
  have hg : Measurable g := (hf 1).sub (hf 0)
  have hflat (a : ℝ) (ha : 0 ≤ a) :
      ∀ᵐ ω ∂X.law, g (0,X.piece a t ω) = X.gradient a t 0 0 ω := by
    filter_upwards [hk.1,hr a ha] with ω hω hw
    have hp := (piece_output hω.1 hω.2 ha ht 0 1).1
    have h₁ : f 1 (0,X.piece a t ω) = X.score a t 0 1 ω :=
      hw 0 1 _ (hp 1 le_rfl)
    have h₀ : f 0 (0,X.piece a t ω) = X.score a t 0 0 ω :=
      hw 0 0 _ (hp 0 (by decide))
    unfold g
    rw [h₁,h₀]
    simpa only [zero_add,sub_zero] using X.score_diff a t 0 0 ω
  refine ⟨fun z => |g z - g (0,z.2)|,continuous_abs.measurable.comp
    (hg.sub (hg.comp (measurable_const.prodMk measurable_snd))),?_,?_⟩
  · filter_upwards [hk.1,hr 0 le_rfl,hflat 0 le_rfl] with ω hω hw hg₀
    intro P
    have he (y : ℤ) : f y (P,X.piece 0 t ω) = X.evolve t P ω y :=
      hw P y _ (evolve_output h hω.1 hω.2 t P y)
    rw [hg₀]
    simp only [freshError,g,he]
  intro s hs
  filter_upwards [hk.1,hr s hs,hflat s hs] with ω hω hw hg₀
  let P := repin (fun i => X.score 0 s 0 i ω)
  have hp := (piece_output hω.1 hω.2 hs ht 0 1).2
  have h₁ : f 1 (P,X.piece s t ω) = X.score 0 (s+t) 0 1 ω - X.score 0 s 0 0 ω :=
    hw P 1 _ (hp 1 le_rfl)
  have h₀ : f 0 (P,X.piece s t ω) = X.score 0 (s+t) 0 0 ω - X.score 0 s 0 0 ω :=
    hw P 0 _ (hp 0 (by decide))
  have he : g (P,X.piece s t ω) = X.gradient 0 (s+t) 0 0 ω := by
    unfold g
    rw [h₁,h₀,sub_sub_sub_cancel_right]
    simpa only [zero_add,sub_zero] using X.score_diff 0 (s+t) 0 0 ω
  rw [hg₀,he]

end TetrominoDeposition.Ages.Diagram
