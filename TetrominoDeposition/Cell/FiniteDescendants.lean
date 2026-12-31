/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.ReturnMass
public import Mathlib.Order.Interval.Set.OrdConnectedLinear
public import Mathlib.Order.Interval.Set.Card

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

lemma mass_of_count (D : Set ℤ) :
    (∑' y : ℤ, D.indicator (fun _ => (1:ℝ≥0∞)) y) = D.encard := by
  rw [← tsum_subtype,ENNReal.tsum_set_one]

lemma descendants_finite (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r t : Time) :
    ∀ᵐ ω ∂P, (descendants u r t (parentRecord N B R ω)).Finite ∧
      OrdConnected (descendants u r t (parentRecord N B R ω)) := by
  have mu : Measurable fun _ : ParentHistory => (1:ℝ≥0∞) := measurable_const
  have hf := ae_lt_top' (incoming_meas h hr mu u r t) (by
    simp only [Function.comp_apply]
    rw [incoming_mass h hr mu u r t]
    simp)
  filter_upwards [hf,(depth_and_good h.1).2] with ω hs hw
  refine ⟨?_,descendant_interval hw u r t⟩
  simp only [Function.comp_apply,incoming,mass_of_count,ENat.toENNReal_lt_top,
    Set.encard_lt_top_iff] at hs
  exact hs

def markedEdge (D : Set ℤ) (m : ℕ) := {y ∈ D | y + (m:ℤ) ∉ D}

lemma markedEdge_interval (a b : ℤ) (m : ℕ) :
    markedEdge (Icc a b) m = Icc (max a (b+1-m)) b := by
  ext i
  simp only [markedEdge,mem_ofPred_eq,mem_Icc]
  omega

lemma markedEdge_size {D : Set ℤ} (hf : D.Finite) (ho : OrdConnected D) (m : ℕ) :
    (markedEdge D m).ncard = min D.ncard m := by
  rcases D.eq_empty_or_nonempty with he|he
  · simp [he,markedEdge]
  rw [(he.ordConnected_iff_of_bdd hf.bddBelow hf.bddAbove).mp ho,
    markedEdge_interval,Set.ncard_Icc,Set.ncard_Icc,Int.card_Icc,Int.card_Icc]
  omega

end TetrominoDeposition.Cell
