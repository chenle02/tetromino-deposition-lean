/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofTilt.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Data
public import TetrominoDeposition.Sh.PhysicalScale.Batch
public import TetrominoDeposition.Sh.PhysicalScale.Score

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical
open Shells Shells.Variables
open Cell (Bits)

lemma speedFacts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hm : Clocks P N) :
    (∀ t h i, Integrable (anchorScore N t h i) P) ∧
    (∀ t h, anchorMean P N t h ≤ t * anchorSpeed P N h) ∧
    (∀ h, Tendsto (fun t : Time => anchorMean P N t h / t) atTop (𝓝 (anchorSpeed P N h))) ∧
    ConvexOn ℝ univ (anchorSpeed P N) ∧ 0 ≤ anchorSpeed P N 0 := by
  obtain ⟨g,hg⟩ := anchorSpeeds
  obtain ⟨he,hi,hu,hl,_,hc,_,hp⟩ := hg Ω P N hm
  rw [he]
  exact ⟨hi,hu,hl,hc,zero_le_one.trans (by simpa using hp 0)⟩

lemma anchorInt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hm : Clocks P N) (t : Time) (h : ℝ) (i : ℤ) :
    Integrable (anchorScore N t h i) P := (speedFacts hm).1 t h i

namespace Excess

open Cell Endgame Function Cell.PhysicalExcess Cell.PhysicalScaleRatio Gaussian
open scoped ENNReal

def excessSet {Ω : Type*} (N : Ω → Counts)
    (v₀ b : ℝ) (w l : Time) (z L D e : ℝ) : Set Ω :=
  {ω | ∃ x y q : ℤ, q ∈ prices (N ω) PhysicalScale.M w (w + l) x y ∧
    |(y : ℝ) - z| ≤ D * b ^ 2 ∧
    -L ≤ ((q : ℝ) - (l : ℝ) * v₀) / b ∧
    1 + e < ((x : ℝ) - (y : ℝ)) / b ^ 2}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The book's A at p = h b and width b². -/
def tilted (N : Ω → Counts) (v₀ h b : ℝ) (t : Time) (y : ℤ) (ω : Ω) : ℝ :=
  (anchorScore N t h y ω - (t : ℝ) * v₀) / (h * b ^ 2)

/-- The normalization for concatenation at one slope h with k = κ(h). -/
def scaled (N : Ω → Counts) (v₀ h k : ℝ) (t : Time) (y : ℤ) (ω : Ω) : ℝ :=
  (anchorScore N t h y ω - (t : ℝ) * v₀) / ((t : ℝ) * k)

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma tilted_int (hm : Clocks P N) (v₀ h b : ℝ) (t : Time) (y : ℤ) :
    Integrable (tilted N v₀ h b t y) P :=
  ((anchorInt hm t h y).sub
    (integrable_const ((t : ℝ) * v₀))).div_const _

lemma scaled_int (hm : Clocks P N) (v₀ h k : ℝ) (t : Time) (y : ℤ) :
    Integrable (scaled N v₀ h k t y) P :=
  ((anchorInt hm t h y).sub
    (integrable_const ((t : ℝ) * v₀))).div_const _

end Excess

end TetrominoDeposition.Sh.PhysicalScale
