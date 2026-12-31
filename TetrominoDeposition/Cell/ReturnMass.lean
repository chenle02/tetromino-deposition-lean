/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.LineTransport

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {B R : Ω → Bits} {α β : unitInterval} {r t : Time}
  {p : ParentHistory} {y : ℤ}

def incoming (u : ℝ) (r t : Time) (U : ParentHistory → ℝ≥0∞) (p : ParentHistory) :=
  ∑' y : ℤ, (descendants u r t p).indicator (fun i => U (moveHistory i p)) y

lemma incoming_translation (h : MarkedClocks α P N B) (R : Ω → Bits)
    (U : ParentHistory → ℝ≥0∞) (u : ℝ) (r t : Time) :
    incoming u r t U ∘ parentRecord N B R =ᵐ[P] fun ω =>
      ∑' i : ℤ, sendTo u r t U i (moveHistory i (parentRecord N B R ω)) := by
  filter_upwards [read_moved h R u r t] with ω hw
  apply tsum_congr
  intro i
  simp only [sendTo,hw,zero_add]
  by_cases he : i ∈ descendants u r t (parentRecord N B R ω)
  · rw [indicator_of_mem he]
    change ancestor u r t (parentRecord N B R ω) i = 0 at he
    simp [he]
  · rw [indicator_of_notMem he]
    change ¬ ancestor u r t (parentRecord N B R ω) i = 0 at he
    exact (ite_eq_right (by omega : ancestor u r t (parentRecord N B R ω) i - i ≠ -i)).symm

lemma incoming_meas (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    {U : ParentHistory → ℝ≥0∞} (hu : Measurable U) (u : ℝ) (r t : Time) :
    AEMeasurable (incoming u r t U ∘ parentRecord N B R) P := by
  refine AEMeasurable.congr ?_ (incoming_translation h R U u r t).symm
  exact (Measurable.tsum fun i => (sendTo_meas hu u r t i).comp
    ((move_measurable i).comp (parentRecord_meas h hr))).aemeasurable

lemma incoming_mass (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    {U : ParentHistory → ℝ≥0∞} (hu : Measurable U) (u : ℝ) (r t : Time) :
    (∫⁻ ω, incoming u r t U (parentRecord N B R ω) ∂P) =
      ∫⁻ ω, U (parentRecord N B R ω) ∂P := by
  change (∫⁻ ω, (incoming u r t U ∘ parentRecord N B R) ω ∂P) = _
  rw [lintegral_congr_ae (incoming_translation h R U u r t),
    line_transport h hr (fun i => sendTo_meas hu u r t i)]
  exact lintegral_congr fun _ => send_total _ _ _ _ _

end TetrominoDeposition.Cell
