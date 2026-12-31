/-
Le Chen. Independent copies of a strip maximum after a deterministic restart. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.CopiesLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

/-- One family of readers on the given clocks, with the same choice of
reader for both occurrences of each centre. The restart preserves all
route words on the window, including cuts exactly at either end. -/
theorem stripCopies.{u} (hr : StripReader) : StripCopies.{u} := by
  intro α Ω _ P _ N M hc w t v₀ b ζ K ht hb hζ hw k
  obtain ⟨ρ,hρ,hcρ,f,hf,he⟩ := build_model hc
  let g := late w ∘ f
  have hp : MeasurePreserving g P ρ := (late_mp hcρ w).comp hf
  obtain ⟨F,hF⟩ := on_films hr ht v₀ b ζ K hb hζ
  refine ⟨fun z => F z ∘ g, fun z => ⟨(hF z).1.comp hp.measurable, ?_, ?_, ?_⟩⟩
  · filter_upwards [he,hf.quasiMeasurePreserving.ae (film_ready hcρ),
      hp.quasiMeasurePreserving.ae (film_ready hcρ)] with ω he' h₁ h₂
    have hv := (hF z).2.1 (g ω) h₂.1
    change IsGreatest (physicalStripValues (resumeAt w (tape (f ω))).1
      (resumeAt w (tape (f ω))).2 0 t z v₀ b ζ K) (F z (g ω)) at hv
    rw [values_restart (X := tape (f ω)) h₁.1,he'] at hv
    exact hv
  · apply (indep_pull_iff hp (hF z).1 (hF (z+k)).1).mpr
    exact strip_independent hcρ ht hw (Int.le_ceil _)
      (hF z).1 (hF (z+k)).1 (hF z).2.2 (hF (z+k)).2.2
  exact (ramp_pull hp (hF z).1.aemeasurable).trans
    ((strip_same_law hcρ (hF z).1 (hF (z+k)).1 (hF z).2.1 (hF (z+k)).2.1).trans
      (ramp_pull hp (hF (z+k)).1.aemeasurable).symm)

end TetrominoDeposition.Cell.PhysicalConfinement
