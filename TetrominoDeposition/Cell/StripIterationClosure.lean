/-
Le Chen. Choose both cutoffs before the probability space. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripIterationTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripIteration

universe v

theorem stripIteration : StripIteration.{v} := by
  intro α hα a c ha hc
  by_cases laws : ∃ (ρ : Measure Film) (_ : IsProbabilityMeasure ρ),
      MarkedClocks α ρ frames flags ∧
      let g := velocity ρ frames (marks ∘ flags)
      leftRate g a < (α:ℝ) ∧
        ∀ d ∈ Ioc (0:ℝ) 1, leftRate g a+c*d^2 ≤ leftRate g (a+d)
  · obtain ⟨ρ,_,hr,hx,hy⟩ := laws
    have choose := StripIteration.film stripChoices α hα ρ hr a c ha hc hx hy
    filter_upwards [choose] with H hH
    intro A q
    filter_upwards [hH] with X hX
    intro T hT Ω _ P _ N M hm g _ _ K ζ hk hz hζ h hu u hw hs F m hmed
    have hv : g = velocity ρ frames (marks ∘ flags) := velocity_model hm hr
    have hu' := usable_model (H:=h) (a:=a) (q:=q) hm hr hu
    refine transfer hm hr T u m q A (envelope h g a u T) hmed ?_
    rw [hv] at hs ⊢
    exact hX T hT K ζ hk hz hζ hu' u hw hs m
  · refine Eventually.of_forall fun H => ?_
    intro A q
    refine Eventually.of_forall fun X => ?_
    intro T _ Ω _ P _ N M hm g hx hy
    obtain ⟨ρ,hp,hr,_⟩ := build_model hm
    have hv : g = velocity ρ frames (marks ∘ flags) := velocity_model hm hr
    rw [hv] at hx hy
    exact (laws ⟨ρ,hp,hr,hx,hy⟩).elim

end TetrominoDeposition.Cell
