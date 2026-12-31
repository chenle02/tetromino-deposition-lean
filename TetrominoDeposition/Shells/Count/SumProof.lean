/-
Le Chen. Exterior moment induction for the count of meetings. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.SumOutput
public import TetrominoDeposition.Shells.Count.SumConditional

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

variable {Y : Type*} [MeasurableSpace Y] {I : Type} [Fintype I]

/-- The one-centre comparison, a deterministic output bound and the
previous conditional moment suffice for the next conditional moment. -/
lemma moment_step {ρ : Measure (AxisZ × Y)} [IsProbabilityMeasure ρ]
    {r W : ℝ} {p : ℕ} {K A : ℝ≥0∞} {M : ℕ} {G G' : Centre → Set AxisZ}
    {E E' F : Centre → Set (AxisZ × Y)} {z : I → Centre}
    (hg : ∀ a, MeasurableSet (G a)) (he : ∀ a, MeasurableSet (E a))
    (hg' : ∀ a, MeasurableSet (G' a)) (he' : ∀ a, MeasurableSet (E' a))
    (hf : ∀ a, MeasurableSet (F a))
    (hm : ∀ᵐ w ∂ρ, (∑ i, (F (z i)).indicator (fun _ => (1:ℝ≥0∞)) w) ≤ M)
    (hprev : Moment ρ r W p K G' E' z)
    (hcomp : ∀ H : Set (AxisZ × Y), MeasurableSet H → Exterior r W z (fun w => w ∈ H) →
      ∀ i, (∫⁻ w, (H ∩ (E (z i) ∩ Prod.fst ⁻¹' G (z i))).indicator
          (fun w => tally G E z w ^ p) w ∂ρ) ≤
        A * ∫⁻ w, (H ∩ F (z i)).indicator (fun w => (tally G' E' z w + M)^p) w ∂ρ) :
    Moment ρ r W (p+1) (sumBound p K A M) G E z := by
  apply moment_of_events
  intro H hH hExt
  rw [tally_power hH hg he]
  refine (Finset.sum_le_sum (fun i _ => hcomp H hH hExt i)).trans ?_
  rw [← Finset.mul_sum, sumBound, mul_assoc A]
  exact mul_le_mul_of_nonneg_left
    (sum_output hH (fun i => F (z i)) (fun i => hf (z i))
      (tally_meas hg' he' z) hm (hprev.1 H hH hExt)) bot_le

end TetrominoDeposition.Shells.Count
