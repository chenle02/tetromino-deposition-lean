/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.CommonSite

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

omit [IsProbabilityMeasure P] in
lemma window_count_mean (h : MarkedClocks α P N B) (hrt : r ≤ T) :
    (∫⁻ ω, ((N ω 0 T - N ω 0 r : ℕ) : ℝ≥0∞) ∂P) = (↑(T-r) : ℝ≥0∞) := by
  have hl := h.1.2.2.2.2 0 r T hrt
  have he := size_shift (T-r) (fun _ => 1)
  simp only [mul_one,lintegral_const,measure_univ] at he
  have hf := lintegral_map' (measurable_of_countable
    (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable hl.aemeasurable
  rw [hl.map_eq,he] at hf
  exact hf.symm

lemma independent_bill (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (hrt : r ≤ T) :
    let H := parentRecord N B R
    (∫⁻ z, fullBill u r T (H z.1,H z.2) ∂P.prod P) = 3 * (↑(T-r) : ℝ≥0∞) := by
  intro H
  have hm : Measurable H := parentRecord_meas h hr
  have mf : Measurable fun z : Ω × Ω => ∑' i, rowBill u r T i (H z.1,N z.2 0) :=
    Measurable.tsum fun i => (rowBill_meas u r T i).comp
      ((hm.comp measurable_fst).prodMk
        ((show Measurable (fun ω => N ω 0) from h.1.1.eval).comp measurable_snd))
  rw [sum_rows h hr,lintegral_prod_symm' _ mf]
  change (∫⁻ w, ∫⁻ ω, ∑' i, rowBill u r T i (parentRecord N B R ω,N w 0) ∂P ∂P) = _
  simp_rw [common_row h hr]
  rw [lintegral_const_mul' _ _ (by norm_num),window_count_mean h hrt]

end TetrominoDeposition.Cell
