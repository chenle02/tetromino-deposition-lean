/-
Le Chen. I1. Physical scores of the upright bar. Book, Chapter 20. Compare
Sh/AnchorSpeed. Here the conversion at every time is exact.
-/
module

public import TetrominoDeposition.Sh.UprightGrowthTarget
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Cell.VelocityClosure
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.RealMeanBound

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace TetrominoDeposition.Sh.Upright.Growth

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma inputs (hn : Clocks P N) :
    Inputs (Measure.dirac ((1,true) : Mark)) P N (fun _ _ => (1,true)) :=
  physicalInputs Ω P N hn _ (.inr rfl)

def physical (N : Ω → Counts) (t : Time) (u : ℝ) (i : ℤ) :=
  scoreFromZero N (fun _ _ => (1,true)) .output (4*u) i t

lemma normalized (hn : Clocks P N) (t : Time) (u : ℝ) (i : ℤ) :
    field N t u i =ᵐ[P] fun ω => physical N t u i ω / 4 :=
  (search_event hn).mono fun _ h =>
    (barConversion.2 _ h.1).2.2.2 h.2 i (initialWindow t) .output u

lemma field_int (hn : Clocks P N) (t : Time) (u : ℝ) (i : ℤ) :
    Integrable (field N t u i) P :=
  ((fromZero_int (inputs hn) .output (4*u) i t).div_const 4).congr
    (normalized hn t u i).symm

lemma mean_eq (hn : Clocks P N) (t : Time) (u : ℝ) :
    mean P N t u = (∫ ω, physical N t u 0 ω ∂P) / 4 := by
  rw [mean, integral_congr_ae (normalized hn t u 0), integral_div]

lemma mean_le (hn : Clocks P N) (t : Time) (u : ℝ) :
    mean P N t u ≤ t * speed P N u := by
  rw [mean_eq hn, speed, ← mul_div_assoc, mul_comm]
  exact div_le_div_of_nonneg_right (mean_below_speed (inputs hn) .output (4*u) 0 t)
    (by norm_num)

lemma mean_limit (hn : Clocks P N) (u : ℝ) :
    Tendsto (fun t : Time => mean P N t u / t) atTop (𝓝 (speed P N u)) := by
  have hμ : 0 < Measure.dirac ((1,true) : Mark) {g | interacting g} := by
    rw [Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    have : ((1,true) : Mark) ∈ {g | interacting g} := .inl rfl
    simp [this]
  have h := ((commonVelocity _ hμ Ω P N _ (inputs hn)).2.1 .output (4*u) 0).2
  refine (h.div_const 4).congr fun t => ?_
  change (∫ ω, physical N t u 0 ω ∂P) / t / 4 = _
  rw [mean_eq hn]
  ring

end TetrominoDeposition.Sh.Upright.Growth
