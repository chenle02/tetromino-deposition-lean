/-
Le Chen. Move the median test from the film to the given clocks. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripIterationFilm
public import TetrominoDeposition.Cell.StripChoicesClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripIteration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
  {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma transfer (hc : MarkedClocks α P N M) (hr : MarkedClocks α ρ frames flags)
    (T : Time) (u m q A : ℝ) (B : ℝ → ℝ)
    (hm : isMedian P (scoreFromZero N (marks ∘ M) .output u 0 T) m)
    (ho : isMedian ρ (recordScore T u ∘ tape) m →
      ∀ x : ℝ, 0 < x →
        x*(ρ.real {f | x < |(recordScore T u ∘ tape) f-m|})^(1/q)/B x ≤ A⁻¹) :
    ∀ x : ℝ, 0 < x →
      x*(P.real {ω | x < |scoreFromZero N (marks ∘ M) .output u 0 T ω-m|})^(1/q)/B x ≤ A⁻¹ := by
  have he : IdentDistrib (recordScore T u ∘ tape)
      (scoreFromZero N (marks ∘ M) .output u 0 T) ρ P := by
    change IdentDistrib (filmScore T u) _ ρ P
    rw [show filmScore T u = _ from funext (score_film T u)]
    exact (gain_equiv hc hr T u 0).symm
  intro x hx
  by_contra! hf
  obtain ⟨y,hy,hy'⟩ := StripChoices.failure (m:=m) (A:=A) (q:=q) (B:=B) he ⟨x,hx,hf⟩
  exact hy'.not_ge (ho (StripChoices.median he hm) y hy)

end StripIteration

end TetrominoDeposition.Cell
