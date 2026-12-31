module

public import TetrominoDeposition.Cell.InsertCounts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} {D : Set ClockField}

variable (g : Bins ι) {X : Ω → ClockField}

lemma test_integral (mx : Measurable X) (hm : MeasurableSet D) :
    (∫⁻ ω, test D (X ω) ∂P) = P (X ⁻¹' D) := by
  rw [← lintegral_indicator_one (mx hm)]
  apply lintegral_congr
  intro ω
  by_cases hd : X ω ∈ D <;> simp [test,hd]

lemma Bins.mass (mx : Measurable X) [Fintype ι] (hm : MeasurableSet D)
    (n : ι → ℕ) (i : ι) :
    binMass P X (g.atom D n) (g.tag i) (g.lo i) (g.hi i) =
    (n i : ℝ≥0∞) * P (X ⁻¹' g.atom D n) := by
  rw [← test_integral mx (g.atom_meas hm n), ← lintegral_const_mul (f := fun ω => test (g.atom D n) (X ω)) _
    ((test_meas (g.atom_meas hm n)).comp mx)]
  apply lintegral_congr
  intro ω
  by_cases hd : X ω ∈ g.atom D n
  · rw [show binCount (g.tag i) (g.lo i) (g.hi i) (X ω) = n i from congrFun hd.2 i]
  · simp [test,hd]

def Bins.massReal (P : Measure Ω) (X : Ω → ClockField) (D : Set ClockField)
    (n : ι → ℕ) := P.real (X ⁻¹' g.atom D n)

lemma Bins.total (n : ι → ℕ) :
    g.massReal P X univ n = P.real {ω | g.counts (X ω) = n} := by
  simp [massReal, atom, preimage]

lemma Bins.nonneg (D : Set ClockField) (n : ι → ℕ) :
    0 ≤ g.massReal P X D n := measureReal_nonneg

lemma Bins.le_total [IsProbabilityMeasure P] (D : Set ClockField) (n : ι → ℕ) :
    g.massReal P X D n ≤ g.massReal P X univ n :=
  measureReal_mono fun _ h => ⟨mem_univ _,h.2⟩

end TetrominoDeposition.Cell
