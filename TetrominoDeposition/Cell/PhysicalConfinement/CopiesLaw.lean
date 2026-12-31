/-
Le Chen. Translate a reader by an integer and identify the two maxima in law. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.CopiesJoint
public import TetrominoDeposition.Cell.PhysicalConfinement.CopiesShift
public import TetrominoDeposition.Cell.FilmShift
public import TetrominoDeposition.Cell.LiftRamp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

def givesMaximum (t : Time) (z v₀ b ζ K : ℝ) (F : Film → ℝ) :=
  ∀ f : Film, good (frames f) →
    IsGreatest (physicalStripValues (frames f) (tape f).2 0 t z v₀ b ζ K) (F f)

lemma on_films (hr : StripReader) {t : Time} (ht : 0 < (t : ℝ))
    (v₀ b ζ K : ℝ) (hb : 0 < b) (hζ : 0 < ζ) :
    ∃ F : ℝ → Film → ℝ, ∀ z : ℝ, Measurable (F z) ∧
      givesMaximum t z v₀ b ζ K (F z) ∧ readsOn t z b ζ (F z) := by
  choose G hG using fun z => hr t ht z v₀ b ζ K hb hζ
  refine ⟨fun z => G z ∘ readBits, fun z => ⟨(hG z).1.comp readBits_meas, ?_, ?_⟩⟩
  · intro f hf
    rw [tape_eq]
    exact (hG z).2.1 (readBits f) hf
  intro f g hf hg he
  exact (hG z).2.2 (readBits f) (readBits g) hf hg he

lemma strip_same_law {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : MarkedClocks α ρ frames flags) {t : Time} {z v₀ b ζ K : ℝ} {k : ℤ}
    {F G : Film → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hf : givesMaximum t z v₀ b ζ K F) (hg : givesMaximum t (z+k) v₀ b ζ K G) :
    IdentDistrib F G ρ ρ := by
  have hp := roll_mp hc k
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq hF.aemeasurable ?_)
    (ramp_pull hp hG.aemeasurable)
  filter_upwards [film_ready hc,hp.quasiMeasurePreserving.ae (film_ready hc)] with f h₁ h₂
  have h := (roll_moves f k).values t z v₀ b ζ K
  have hm := hf f h₁.1
  change physicalStripValues (frames f) (tape f).2 0 t z v₀ b ζ K =
    physicalStripValues (frames (roll k f)) (tape (roll k f)).2 0 t (z+k) v₀ b ζ K at h
  rw [h] at hm
  exact hm.unique (hg _ h₂.1)

end TetrominoDeposition.Cell.PhysicalConfinement
