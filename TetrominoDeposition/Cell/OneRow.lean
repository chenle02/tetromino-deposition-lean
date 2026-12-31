/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.DiscardedRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits}

lemma common_entry (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (q : ClockRow) (k : ℕ) :
    (∫⁻ ω, ∑' i, rowEntry u r T i k (parentRecord N B R ω,q) ∂P) =
      if k ∈ Finset.Ico (q r) (q T) then 3 else 0 := by
  by_cases hk : k ∈ Finset.Ico (q r) (q T)
  · simp only [rowEntry,hk,↓reduceIte]
    exact near_mass h hr u r (arrival_horizon _ _ _ _)
  simp [rowEntry,hk]

lemma common_row (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (q : ClockRow) :
    (∫⁻ ω, ∑' i, rowBill u r T i (parentRecord N B R ω,q) ∂P) =
      3 * ((q T - q r : ℕ) : ℝ≥0∞) := by
  let f (k : ℕ) (ω : Ω) := ∑' i, rowEntry u r T i k (parentRecord N B R ω,q)
  have mf (k : ℕ) : Measurable (f k) :=
    Measurable.tsum fun i => (rowEntry_meas u r T i k).comp
      ((parentRecord_meas h hr).prodMk measurable_const)
  have he (ω : Ω) : (∑' i, rowBill u r T i (parentRecord N B R ω,q)) =
      ∑' k, f k ω := tsum_comm
  simp_rw [he]
  rw [lintegral_tsum (fun k => (mf k).aemeasurable)]
  have ht (k : ℕ) : (∫⁻ ω, f k ω ∂P) =
      if k ∈ Finset.Ico (q r) (q T) then 3 else 0 := common_entry h hr u r T q k
  simp_rw [ht]
  rw [tsum_eq_sum (s:=Finset.Ico (q r) (q T)) (fun k hk => ite_eq_right hk),
    Finset.sum_congr rfl (fun k hk => ite_eq_left hk)]
  simp [mul_comm]

end TetrominoDeposition.Cell
