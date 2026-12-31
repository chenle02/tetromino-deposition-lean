/-
Le Chen. One short window at a site (I7, step (a)). Split the clocks on the three sites around
y over physical time ρ by the record pattern after 0: with no ring at y the height at y is
unchanged, and with exactly one ring at y and none beside it the height is updated once
(`no_step`, `single_step`). These events depend on the clocks only, so their masses factor out
of the mean over ν ⊗ law. Book, Chapter 14 (the generator), applied to a general initial
profile.
-/
module

public import TetrominoDeposition.Speed.GainAdditive
public import TetrominoDeposition.Cell.PatternContribution
public import TetrominoDeposition.Cell.PastObservation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

section Deterministic

variable {n : Counts} {b : Bits}

lemma flow_quiet_site (hn : good n) (ρ : Time) (H : Profile ℝ) (y : ℤ)
    (hq : resumeAt 0 (n, marks b) ∈ quietSet (halo {y}) ρ) :
    flow realStep n (marks b) 0 H ρ y = H y := by
  have hzero : elapsed 0 n y ρ = 0 := pattern_iff.mp hq y (self_halo {y} (by simp))
  have hw := read_window hn b 0 ρ H
  rw [zero_add] at hw
  rw [hw]
  exact no_step (elapsed_regular hn.1 0) _ hzero H

lemma flow_single_off (hn : good n) (ρ : Time) (H : Profile ℝ) (y : ℤ) {p : Tag}
    (hs : resumeAt 0 (n, marks b) ∈ singleSet (halo {y}) ρ p) (hp : p.1 ≠ y) :
    flow realStep n (marks b) 0 H ρ y = H y := by
  have hzero : elapsed 0 n y ρ = 0 := by
    have h := pattern_iff.mp hs.1 y (self_halo {y} (by simp))
    rw [spikeCount, if_neg hp] at h
    exact h
  have hw := read_window hn b 0 ρ H
  rw [zero_add] at hw
  rw [hw]
  exact no_step (elapsed_regular hn.1 0) _ hzero H

lemma flow_single_at (hn : good n) (ρ : Time) (H : Profile ℝ) (y : ℤ) (e : Bool)
    (hs : resumeAt 0 (n, marks b) ∈ singleSet (halo {y}) ρ (y, e)) :
    flow realStep n (marks b) 0 H ρ y = siteLaunch 0 (y, e) H y := by
  have hy : y ∈ ({y} : Finset ℤ) := by simp
  have hx : ∀ i ∈ halo {y}, elapsed 0 n i ρ = spikeCount y i := pattern_iff.mp hs.1
  have hc : elapsed 0 n y ρ = 1 := by rw [hx _ (self_halo _ hy)]; simp [spikeCount]
  have hm : elapsed 0 n (y-1) ρ = 0 := by
    rw [hx _ (minus_halo hy), spikeCount, ite_eq_right (by omega)]
  have hp : elapsed 0 n (y+1) ρ = 0 := by rw [hx _ (plus_halo hy)]; simp [spikeCount]
  have hb : marks (futureBits n b 0) ((y, e).1, 0) = cell (y, e).2 := hs.2
  have hw := read_window hn b 0 ρ H
  rw [zero_add] at hw
  have h0 : withSlope 0 H = H := funext fun i => by simp [withSlope]
  have := single_step (p := (y, e)) (elapsed_regular hn.1 0) hc hb hm hp H 0
  rw [h0] at this
  rw [hw, this]
  simp [withSlope]

end Deterministic

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

/-- The local launch rate at site y. -/
def q0At (X : Diagram Ω) (u : ℝ) (y : ℤ) (P : Profile ℝ) : ℝ :=
  max X.d (max (grad P y + u) (-grad P (y - 1) - u))

/-- The physical height change at y, scaled to sticky units. -/
def bump (X : Diagram Ω) (u t : ℝ) (y : ℤ) (z : Profile ℝ × Ω) : ℝ :=
  X.d * (flowOf (X.N z.2) (X.B z.2) (physProfile X u z.1) (X.physical t) y -
    physProfile X u z.1 y)

lemma gain0_eq_bump (X : Diagram Ω) (u t : ℝ) (y : ℤ) (z : Profile ℝ × Ω) :
    gain0 X u t y z.1 z.2 = bump X u t y z - X.drift * t := by
  have hd0 := d_pos X
  simp only [gain0, bump, evolveAt, Diagram.evolve, flowOf]
  change X.d * flow realStep (X.N z.2) (marks (X.B z.2)) 0 (physProfile X u z.1) (X.physical t) y -
    X.drift * t - u * y - z.1 y = _
  generalize flow realStep (X.N z.2) (marks (X.B z.2)) 0 (physProfile X u z.1) (X.physical t) y = f
  simp only [physProfile]
  field_simp
  ring

/-- The record pattern after 0, as a function on ν ⊗ law. -/
def pattern0 (X : Diagram Ω) (z : Profile ℝ × Ω) : Catalogue :=
  afterRecord X.N (marks ∘ X.B) 0 z.2

lemma pattern0_measurable (X : Diagram Ω) : Measurable (pattern0 X) :=
  (after_meas (cell_inputs X.clocks) 0).comp measurable_snd

/-- A function of the profile on an event of the clocks. -/
lemma setIntegral_split (hν : IsProbabilityMeasure ν) {g : Profile ℝ → ℝ} (hg : Integrable g ν)
    {S : Set Catalogue} (hS : MeasurableSet S) :
    ∫ z in pattern0 X ⁻¹' S, g z.1 ∂(ν.prod X.law) =
      (∫ P, g P ∂ν) * X.law.real (afterRecord X.N (marks ∘ X.B) 0 ⁻¹' S) := by
  haveI := X.prob
  have hR := after_meas (cell_inputs X.clocks) 0
  rw [← integral_indicator ((pattern0_measurable X) hS)]
  have e : (pattern0 X ⁻¹' S).indicator (fun z : Profile ℝ × Ω => g z.1) =
      fun z => g z.1 * (afterRecord X.N (marks ∘ X.B) 0 ⁻¹' S).indicator (fun _ => (1:ℝ)) z.2 := by
    funext z
    by_cases h : z ∈ pattern0 X ⁻¹' S
    · rw [indicator_of_mem h, indicator_of_mem (show z.2 ∈ _ from h), mul_one]
    · rw [indicator_of_notMem h, indicator_of_notMem (show z.2 ∉ _ from h), mul_zero]
  rw [e, integral_prod_mul, integral_indicator (hR hS)]
  simp [Measure.real]

end TetrominoDeposition.Speed
