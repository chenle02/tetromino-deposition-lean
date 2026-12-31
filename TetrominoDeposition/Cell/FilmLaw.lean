/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmSpeed
public import TetrominoDeposition.Cell.SpatialLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

def pastLaw (ρ : Measure Film) (t : Time) := ρ.map (early t)

lemma save_early (ρ : Measure Film) (t : Time) :
    MeasurePreserving (early t) ρ (pastLaw ρ t) := ⟨early_meas t,rfl⟩

instance past_probability (ρ : Measure Film) [IsProbabilityMeasure ρ] (t : Time) :
    IsProbabilityMeasure (pastLaw ρ t) := (Measure.isProbabilityMeasure_map_iff (early_meas t).aemeasurable).mpr inferInstance

lemma split_film (hc : MarkedClocks α ρ frames flags) (t : Time) :
    MeasurePreserving (separate t) ρ ((pastLaw ρ t).prod ρ) := by
  refine ⟨separate_meas t,?_⟩
  have h := cut_joint (cell_inputs hc) t
  dsimp only at h
  rw [record_tape] at h
  symm
  apply Measure.prod_eq
  intro U V hU hV
  obtain ⟨B,hB,rfl⟩ := film_set hU
  obtain ⟨D,hD,rfl⟩ := film_set hV
  rw [Measure.map_apply (separate_meas t) ((tape_meas hB).prod (tape_meas hD)),
    pastLaw,Measure.map_apply (early_meas t) (tape_meas hB)]
  have he := congrArg (fun ν : Measure (Catalogue × Catalogue) => ν (B ×ˢ D)) h
  rw [Measure.map_apply ((cutPair_meas t).comp tape_meas) (hB.prod hD),
    Measure.prod_prod,Measure.map_apply ((atCut_meas t).comp tape_meas) hB,
    Measure.map_apply tape_meas hD] at he
  exact he

lemma late_mp (hc : MarkedClocks α ρ frames flags) (t : Time) :
    MeasurePreserving (late t) ρ ρ :=
  measurePreserving_snd.comp (split_film hc t)

lemma stitch_mp (hc : MarkedClocks α ρ frames flags) (t : Time) :
    MeasurePreserving (stitch t) ((pastLaw ρ t).prod ρ) ρ :=
  mp_back (split_film hc t) (stitch_meas t) (stitch_left t)

end Chord

end TetrominoDeposition.Cell
