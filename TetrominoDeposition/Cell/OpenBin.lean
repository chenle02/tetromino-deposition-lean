module

public import TetrominoDeposition.Cell.BinIdentity
public import TetrominoDeposition.Cell.PlantedLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def binMass (P : Measure Ω) (X : Ω → ClockField) (D : Set ClockField)
    (p : Tag) (a b : Time) :=
  ∫⁻ ω, (binCount p a b (X ω) : ℝ≥0∞) * test D (X ω) ∂P

lemma insertion_open (h : MarkedClocks α P N B) (p : Tag)
    {D : Set ClockField} (hm : MeasurableSet D) {s : Finset Time} (hs : Sees s D)
    {a b : Time} (hab : a ≤ b) (he : ∀ t ∈ s, t ∉ Ioo a b) :
    binMass P (clocksOf N B) D p a b = (intensity α p.2 : ℝ≥0∞) *
      ∫⁻ u in Ioc (a:ℝ) (b:ℝ), extraMean P (clocksOf N B) D p u := by
  have hc : EqOn (extraMean P (clocksOf N B) D p)
      (fun _ => ∫⁻ ω, test D (insertAt p b (clocksOf N B ω)) ∂P) (Ioc (a:ℝ) (b:ℝ)) := by
    intro u hu
    have hu' : u.toNNReal ∈ Ioc a b :=
      ⟨lt_of_not_ge fun h => hu.1.not_ge (Real.toNNReal_le_iff_le_coe.mp h),
        Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
    exact lintegral_congr fun ω => hs.location he p _ hu'
  rw [binMass,bin_identity h p hm hs hab he,setLIntegral_congr_fun measurableSet_Ioc hc,
    setLIntegral_const,Real.volume_Ioc,ENNReal.coe_mul,← NNReal.coe_sub hab,
    ENNReal.ofReal_coe_nnreal]
  ac_rfl

lemma binMass_add (h : MarkedClocks α P N B) (p : Tag)
    {D : Set ClockField} (hm : MeasurableSet D)
    {a b c : Time} (hab : a ≤ b) (hbc : b ≤ c) :
    binMass P (clocksOf N B) D p a c = binMass P (clocksOf N B) D p a b +
      binMass P (clocksOf N B) D p b c := by
  unfold binMass
  have m := (binCount_meas p a b).comp (clocks_meas h)
  have mf : Measurable (fun ω => (binCount p a b (clocksOf N B ω) : ℝ≥0∞) *
      test D (clocksOf N B ω)) :=
    ((measurable_of_countable fun k : ℕ => (k : ℝ≥0∞)).comp m).mul
      ((test_meas hm).comp (clocks_meas h))
  rw [← lintegral_add_left mf]
  apply lintegral_congr_ae
  filter_upwards [field_paths h] with ω hω
  have e : binCount p a c (clocksOf N B ω) =
      binCount p a b (clocksOf N B ω) + binCount p b c (clocksOf N B ω) := by
    have hab' := (hω p).2 hab
    have hbc' := (hω p).2 hbc
    unfold binCount
    omega
  simp only [e,Nat.cast_add,add_mul]

end TetrominoDeposition.Cell
