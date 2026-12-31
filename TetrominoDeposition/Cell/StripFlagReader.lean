/-
Le Chen. Average a measurable score over the parent before applying the half test. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripFlagNested
public import TetrominoDeposition.Cell.ParentMean
public import TetrominoDeposition.Cell.FilmRefresh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripFlag

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}

def flag (ρ : Measure Film) (t s : Time) (Y : Film → ℝ) (b : Bool) (m z q : ℝ) :=
  parentFlag ρ (fun p => Y (refresh t s p.1 p.2)) b m z q

lemma measurable (hc : MarkedClocks α ρ frames flags) (t s : Time)
    {Y : Film → ℝ} (hy : Measurable Y) (b : Bool) (m z q : ℝ) :
    Measurable (flag ρ t s Y b m z q) := by
  have hm := (second_measurable b m z q).comp (hy.comp (refresh_mp hc t s).measurable)
  exact pick_measurable.comp hm.stronglyMeasurable.integral_prod_right'.measurable

lemma agrees (hc : MarkedClocks α ρ frames flags) (t s : Time) (F : Catalogue → ℝ)
    {Y : Film → ℝ} (he : (F ∘ tape) =ᵐ[ρ] Y) (b : Bool) (m z q : ℝ) :
    flag ρ t s Y b m z q =ᵐ[ρ] parentTest ρ tape F b m z q t s ∘ tape := by
  have hp := (refresh_mp hc t s).quasiMeasurePreserving.ae he
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with f hf
  change pickHalf (∫ g, secondHit b m z q (Y (refresh t s f g)) ∂ρ) =
    pickHalf (∫ g, secondHit b m z q (F (tape (refresh t s f g))) ∂ρ)
  apply congrArg pickHalf
  exact integral_congr_ae (hf.mono fun g hg => congrArg (secondHit b m z q) hg.symm)

lemma unchanged (ρ : Measure Film) (t s h l : Time) (hs : h+l ≤ s)
    (Y : Film → ℝ) (b : Bool) (m z q : ℝ) (v : SlideList) (f g : Film) :
    flag ρ t s Y b m z q (refreshChild (t+h) l v f g) = flag ρ t s Y b m z q f := by
  simp only [flag, parentFlag, comp_apply, parentMass, erase_child t s h l hs]

end StripFlag

end TetrominoDeposition.Cell
