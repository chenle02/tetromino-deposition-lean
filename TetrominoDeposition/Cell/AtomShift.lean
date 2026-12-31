module

public import TetrominoDeposition.Cell.AtomMass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} {D : Set ClockField}

variable (g : Bins ι) [Fintype ι] [DecidableEq ι]

/-- On a fixed count vector, the inserted point has a uniform
location in its bin. Compare with a test on the original field. -/
lemma Bins.shift (h : MarkedClocks α P N B) (hm : MeasurableSet D)
    (n : ι → ℕ) (i : ι) :
    let X := clocksOf N B
    ((n i : ℝ≥0∞) + 1) * P (X ⁻¹' g.atom D (bump n i)) =
      (intensity α (g.tag i).2 : ℝ≥0∞) *
      ∫⁻ u in Ioc (g.lo i : ℝ) (g.hi i : ℝ),
        ∫⁻ ω, test (g.atom D (bump n i)) (insertAt (g.tag i) u.toNNReal (X ω)) ∂P := by
  have e := arbitrary_bin h (g.tag i) (g.atom_meas hm (bump n i)) (g.le i)
  rw [g.mass (clocks_meas h) hm] at e
  simpa only [extraMean, show bump n i i = n i + 1 by simp [bump], Nat.cast_add, Nat.cast_one] using e

lemma Bins.uniform (h : MarkedClocks α P N B) (n : ι → ℕ) (i : ι) :
    let X := clocksOf N B
    ((n i : ℝ) + 1) * g.massReal P X univ (bump n i) =
      (intensity α (g.tag i).2 : ℝ) * ((g.hi i:ℝ) - (g.lo i:ℝ)) *
        g.massReal P X univ n := by
  let X := clocksOf N B
  have he (u : ℝ) (hu : u ∈ Ioc (g.lo i:ℝ) (g.hi i:ℝ)) :
      (∫⁻ ω, test (g.atom univ (bump n i)) (insertAt (g.tag i) u.toNNReal (X ω)) ∂P) =
      P (X ⁻¹' g.atom univ n) := by
    have hu' : u.toNNReal ∈ Ioc (g.lo i) (g.hi i) :=
      ⟨lt_of_not_ge fun h => hu.1.not_ge (Real.toNNReal_le_iff_le_coe.mp h),
        Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
    rw [← test_integral (clocks_meas h) (g.atom_meas MeasurableSet.univ n)]
    apply lintegral_congr_ae
    filter_upwards [field_paths h] with ω hω
    simp [test,Set.indicator,atom,X,g.insert_eq hω i hu' n]
  have e := g.shift h MeasurableSet.univ n i
  dsimp only at e ⊢
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => P (X ⁻¹' g.atom univ n)) he,
      setLIntegral_const,Real.volume_Ioc] at e
  simpa only [X, massReal, Measure.real, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (g.le i))),
    mul_comm, mul_assoc, mul_left_comm] using congrArg ENNReal.toReal e

end TetrominoDeposition.Cell
