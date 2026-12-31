/-
Le Chen. P:sh-chord. Uniform choice of the extension fraction by transfer of the marked
law. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Combine

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring

open Graphical Cell MarkReplace
open Cell.Chord (momentOrder)

universe w

/-- Choose a single marked law with this margin, if one exists, to put
the extension fraction and cutoffs ahead of the choice of clock space. -/
theorem deficit (iteration : MarkStripIteration.{0}) : MarkJoinDeficit.{w} := by
  intro μ _ hμ o a κ c ha hc hκ
  by_cases laws : ∃ (ρ : Measure Film) (_ : IsProbabilityMeasure ρ),
      Inputs μ ρ frames labels ∧ Margin (centred (velocity ρ frames labels) o) a κ c
  · obtain ⟨ρ,_,hr,hmargin⟩ := laws
    obtain ⟨η,hη,hη',choose⟩ := Deficit.film iteration hμ hr ha hc hκ hmargin
    refine ⟨η,hη,hη',?_⟩
    filter_upwards [choose] with H hH
    filter_upwards [hH] with X hX
    intro T L hT hL Ω _ P _ N M hm g _ K ζ hk hz hζ h hu u hw F D
    have hv : g = centred (velocity ρ frames labels) o :=
      congrArg (fun v => centred v o) (velocity_model hm hr)
    have hu' := usable_model (H:=h) (o:=o) (a:=a) (q:=momentOrder H) hm hr hu
    have hs := hX T L hT hL K ζ hk hz hζ hu' u hw
    have he : ∀ t : Time, D t = (t:ℝ)*centred (velocity ρ frames labels) o u -
        ∫ f, scoreFromZero frames labels .output (o+u) 0 t f ∂ρ := fun t => by
      change (t:ℝ)*g u - ∫ ω, scoreFromZero N M .output (o+u) 0 t ω ∂P = _
      rw [hv,(gain_equiv hm hr t (o+u) 0).integral_eq]
    rw [he T,he L,hv]
    exact hs
  · refine ⟨1/2,by norm_num,le_rfl,Eventually.of_forall fun H => Eventually.of_forall fun X => ?_⟩
    intro T L _ _ Ω _ P _ N M hm g hmargin
    obtain ⟨ρ,hp,hr,_⟩ := build_model hm
    have hv : g = centred (velocity ρ frames labels) o :=
      congrArg (fun v => centred v o) (velocity_model hm hr)
    rw [hv] at hmargin
    exact (laws ⟨ρ,hp,hr,hmargin⟩).elim

end TetrominoDeposition.Sh.Link.Centring
