/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.AncestorShift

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

/-- Apply translation separately to each term. -/
lemma line_transport (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    {f : ℤ → ParentHistory → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ ω, ∑' i : ℤ, f i (moveHistory i (parentRecord N B R ω)) ∂P) =
      ∫⁻ ω, ∑' i : ℤ, f i (parentRecord N B R ω) ∂P := by
  have hd (i : ℤ) := (moved_law h hr i).comp (hf i)
  change (∫⁻ ω, ∑' i : ℤ, (f i ∘ moveHistory i ∘ parentRecord N B R) ω ∂P) =
      ∫⁻ ω, ∑' i : ℤ, (f i ∘ parentRecord N B R) ω ∂P
  rw [lintegral_tsum (fun i => (hd i).aemeasurable_fst),
      lintegral_tsum (fun i => (hd i).aemeasurable_snd)]
  exact tsum_congr fun i => (hd i).lintegral_eq

def sendTo (u : ℝ) (r t : Time) (U : ParentHistory → ℝ≥0∞) (i : ℤ) (p : ParentHistory) :=
  if readAncestor u r t p 0 = -i then U p else 0

lemma sendTo_meas {U : ParentHistory → ℝ≥0∞} (hu : Measurable U) (u : ℝ) (r t : Time) (i : ℤ) :
    Measurable (sendTo u r t U i) :=
  Measurable.ite (measurableSet_eq_fun (readAncestor_meas u r t).eval measurable_const)
    hu measurable_const

lemma send_total (U : ParentHistory → ℝ≥0∞) (p : ParentHistory) (u : ℝ) (r t : Time) :
    ∑' i : ℤ, sendTo u r t U i p = U p := by
  rw [tsum_eq_single (-(readAncestor u r t p 0))]
  · simp [sendTo]
  intro i hi
  have he : readAncestor u r t p 0 ≠ -i := by omega
  simp [sendTo,he]

end TetrominoDeposition.Cell
