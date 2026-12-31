/-
Le Chen. An integrable endpoint difference with zero mean. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedImage
public import TetrominoDeposition.Endgame.TripleSeparatedCentered
public import TetrominoDeposition.Endgame.TripleLocalSamples

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Separation

open Graphical

lemma moment_one {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : S → ℝ} {C u : ℝ} (h : Moment μ f 1 C u) : Integrable f μ := by
  apply (integrable_norm_iff h.1.aestronglyMeasurable).mp
  simpa only [Real.norm_eq_abs, Real.rpow_one] using h.2.1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {data : LocalData Ω}
  {ν : Gaussian.Law} {ε : ℝ}

lemma integrable_ends (he : 0 < ε) (hb : ∀ᶠ n : ℕ in atTop, 1 ≤ data.B n)
    (hl : LocalBounds P data ν) :
    ∀ᶠ n : ℕ in atTop,
      let r := Doubling.radius data.B ε n
      Integrable (confined data n r (r / 8)) (P.prod ν) ∧
      Integrable (confined data n (-(r : ℤ)) (r / 8)) (P.prod ν) := by
  obtain ⟨_, _, hg⟩ := hl.1 1 le_rfl
  obtain ⟨_, _, hp⟩ := Physical.path_moments he hb hl (q := 1) (L := 1) le_rfl zero_lt_one
  filter_upwards [hg, hp] with n hg hp
  let r := Doubling.radius data.B ε n
  have hn : (n : Time) ≤ 2 * (n : Time) := by rw [two_mul]; exact le_add_self
  have h (y : ℤ) := moment_one (hg n hn y)
  exact ⟨(h r).sub (moment_one (hp .plus)), (h (-(r : ℤ))).sub (moment_one (hp .minus))⟩

lemma image_mean [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {α : unitInterval} {D : ℝ≥0} {n r : ℕ} {a : Ω → Offers.Row} {Λ : Measure FarSample}
    (hc : MarkedClocks α P data.N data.A) (hw : Gaussian.Walk ν D)
    (hf : HasLaw (localFar data a n r) Λ (P.prod ν))
    (hp : Integrable (confined data n r (r / 8)) (P.prod ν))
    (hm : Integrable (confined data n (-(r : ℤ)) (r / 8)) (P.prod ν)) :
    (∫ s, cutJ s ∂Λ) = 0 ∧ Integrable cutJ Λ := by
  have h : cutJ ∘ localFar data a n r =
      fun w => confined data n r (r / 8) w - confined data n (-(r : ℤ)) (r / 8) w := rfl
  constructor
  · rw [← hf.integral_comp Far.measurable_cutJ.aestronglyMeasurable, h, integral_sub hp hm,
      (confined_law hc hw n (r / 8) r (-(r : ℤ))).integral_eq, sub_self]
  · rw [← hf.map_eq]
    exact (integrable_map_measure Far.measurable_cutJ.aestronglyMeasurable
      hf.aemeasurable).mpr (hp.sub hm)

end TetrominoDeposition.Endgame.Triple.Separation
