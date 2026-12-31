module

public import TetrominoDeposition.Cell.AtomShift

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

lemma Bins.up_step (h : MarkedClocks α P N B) (hm : MeasurableSet D)
    (hd : MonotoneByInsertion P α (clocksOf N B) true D) (n : ι → ℕ) (i : ι) :
    let X := clocksOf N B
    (intensity α (g.tag i).2 : ℝ) * ((g.hi i:ℝ) - (g.lo i:ℝ)) *
      g.massReal P X D n ≤ ((n i : ℝ) + 1) * g.massReal P X D (bump n i) := by
  let X := clocksOf N B
  rcases (show 0 ≤ intensity α (g.tag i).2 from bot_le).eq_or_lt with e|hp
  · dsimp only
    rw [← e]
    simp only [NNReal.coe_zero,zero_mul]
    exact mul_nonneg (by positivity) (g.nonneg _ _)
  have hs : Ioc (g.lo i:ℝ) (g.hi i:ℝ) ⊆ Ioi (0:ℝ) :=
    fun _ hu => lt_of_le_of_lt (g.lo i).coe_nonneg hu.1
  have he :
      (intensity α (g.tag i).2 : ℝ≥0∞) *
        (∫⁻ _u in Ioc (g.lo i:ℝ) (g.hi i:ℝ), P (X ⁻¹' g.atom D n)) ≤
        ((n i : ℝ≥0∞) + 1) * P (X ⁻¹' g.atom D (bump n i)) := by
    rw [g.shift h hm n i]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hs (hd (g.tag i) hp)] with u hu hdu
    have hu' : u.toNNReal ∈ Ioc (g.lo i) (g.hi i) :=
      ⟨lt_of_not_ge fun h => hu.1.not_ge (Real.toNNReal_le_iff_le_coe.mp h),
        Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
    rw [← test_integral (clocks_meas h) (g.atom_meas hm n)]
    apply lintegral_mono_ae
    filter_upwards [field_paths h,hdu] with ω hω hdω
    by_cases he : X ω ∈ g.atom D n
    · have hy : insertAt (g.tag i) u.toNNReal (X ω) ∈ g.atom D (bump n i) :=
        ⟨(show X ω ∈ D → _ from hdω) he.1,(g.insert_eq hω i hu' n).mpr he.2⟩
      unfold X at he hy
      simp [test, he, hy]
    · unfold X at he
      simp [test,he]
  rw [setLIntegral_const,Real.volume_Ioc] at he
  have hf : ((n i : ℝ≥0∞) + 1) * P (X ⁻¹' g.atom D (bump n i)) ≠ ∞ := by finiteness
  simpa only [X,massReal,Measure.real,ENNReal.toReal_mul,ENNReal.coe_toReal,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_natCast,ENNReal.toReal_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (g.le i))),
    mul_comm, mul_assoc, mul_left_comm] using ENNReal.toReal_mono hf he

end TetrominoDeposition.Cell
