/-
Le Chen. Choose the extension fraction and both cutoffs before the probability space. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JoinDeficitFilm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

universe v

theorem joinDeficit : JoinDeficit.{v} := by
  intro α hα a c ha hc
  by_cases laws : ∃ (ρ : Measure Film) (_ : IsProbabilityMeasure ρ),
      MarkedClocks α ρ frames flags ∧
      let g := velocity ρ frames (marks ∘ flags)
      leftRate g a < (α:ℝ) ∧
        ∀ d ∈ Ioc (0:ℝ) 1, leftRate g a+c*d^2 ≤ leftRate g (a+d)
  · obtain ⟨ρ,_,hr,hx,hy⟩ := laws
    obtain ⟨η,hη,hη',choose⟩ := JoinDeficit.film hα hr ha hc hx hy
    refine ⟨η,hη,hη',?_⟩
    filter_upwards [choose] with H hH
    filter_upwards [hH] with X hX
    intro T L hT hL Ω _ P _ N M hm g _ _ K ζ hk hz hζ h hu u hw F D
    have hv : g = velocity ρ frames (marks ∘ flags) := velocity_model hm hr
    have hu' := usable_model (H:=h) (a:=a) (q:=momentOrder H) hm hr hu
    have hs := hX T L hT hL K ζ hk hz hζ hu' u hw
    have he : ∀ t : Time, D t = (t:ℝ)*velocity ρ frames (marks ∘ flags) u -
        ∫ f, scoreFromZero frames (marks ∘ flags) .output u 0 t f ∂ρ := fun t => by
      change (t:ℝ)*g u - ∫ ω, scoreFromZero N (marks ∘ M) .output u 0 t ω ∂P = _
      rw [hv,(gain_equiv hm hr t u 0).integral_eq]
    rw [he T,he L,hv]
    exact hs
  · refine ⟨1/2,by norm_num,le_rfl,Eventually.of_forall fun H => Eventually.of_forall fun X => ?_⟩
    intro T L _ _ Ω _ P _ N M hm g hx hy
    obtain ⟨ρ,hp,hr,_⟩ := build_model hm
    have hv : g = velocity ρ frames (marks ∘ flags) := velocity_model hm hr
    rw [hv] at hx hy
    exact (laws ⟨ρ,hp,hr,hx,hy⟩).elim

end TetrominoDeposition.Cell
