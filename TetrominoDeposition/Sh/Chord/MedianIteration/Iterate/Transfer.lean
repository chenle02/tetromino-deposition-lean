/-
Le Chen. P:sh-chord A4c. Lift the median bound to all realizations. Book, Chapters 14 and 20.
Adapted from Cell/StripIterationTransfer and StripIterationClosure.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Iterate.Film

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord hiding Film frames flags tape childChanges

open Marked (Film frames flags tape)
open Marked.Iterate

/-- Choose both cutoffs on the canonical law. The velocity, the set of
usable constants and the median test have the same values on any
realization of the jar. -/
theorem markStripIterationOfDivision.{w} (division : MarkStripDivision) :
    MarkStripIteration.{w} := by
  intro μ _ hμ m₀ a κ c ha hc hk
  by_cases laws : ∃ (ρ : Measure Film) (_ : IsProbabilityMeasure ρ),
      Inputs μ ρ frames flags ∧ Margin (centred (velocity ρ frames flags) m₀) a κ c
  · obtain ⟨ρ,_,hr,hg⟩ := laws
    have := Marked.law_instance ρ
    have choose := Marked.Iterate.film division hμ hr m₀ a κ c ha hc hk hg
    filter_upwards [choose] with H hH
    intro A q
    filter_upwards [hH] with X hX
    intro T hT Ω _ P _ N M hm g _ K ζ hK hz hζ h hu u hw hs F m hmed x hx
    have hv : g = centred (velocity ρ frames flags) m₀ :=
      congrArg (fun f => centred f m₀) (MarkReplace.velocity_model hm hr)
    have hu' : h.K ∈ markUsable ρ frames flags m₀ h a q :=
      MarkReplace.usable_model (H:=h) hm hr hu
    have he : IdentDistrib (recordScore T (m₀+u) ∘ tape) F ρ P :=
      (MarkReplace.gain_equiv hm hr T (m₀+u) 0).symm
    rw [hv] at hs ⊢
    by_contra! hf
    obtain ⟨y,hy,hy'⟩ := Marked.Iterate.failure (m:=m) (A:=A) (q:=q)
      (B:=envelope h (centred (velocity ρ frames flags) m₀) a u T) he ⟨x,hx,hf⟩
    exact hy'.not_ge (hX T hT K ζ hK hz hζ hu' u hw hs m (Marked.Iterate.median he hmed) y hy)
  · refine Eventually.of_forall fun H => ?_
    intro A q
    refine Eventually.of_forall fun X => ?_
    intro T _ Ω _ P _ N M hm g hg
    obtain ⟨ρ,hp,hr,_⟩ := MarkReplace.build_model hm
    have hv : g = centred (velocity ρ MarkReplace.frames MarkReplace.labels) m₀ :=
      congrArg (fun f => centred f m₀) (MarkReplace.velocity_model hm hr)
    rw [hv] at hg
    exact (laws ⟨ρ,hp,hr,hg⟩).elim

end TetrominoDeposition.Sh.Link
