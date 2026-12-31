/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.OneRow
public import TetrominoDeposition.Cell.PoissonAverage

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

lemma one_row_law (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (i : ℤ) :
    let H := parentRecord N B R
    (∫⁻ z, rowBill u r T i (H z.1,N z.2 i) ∂P.prod P) =
      ∫⁻ z, rowBill u r T i (H z.1,N z.2 0) ∂P.prod P := by
  intro H
  let g := fun j : ℤ => fun z : Ω × Ω => (H z.1,N z.2 j)
  have hm : Measurable H := parentRecord_meas h hr
  have mn (j) : Measurable (g j) := (hm.comp measurable_fst).prodMk
    ((show Measurable (fun ω => N ω j) from h.1.1.eval).comp measurable_snd)
  have he (j) : (P.prod P).map (g j) = (P.map H).prod (P.map fun ω => N ω j) :=
    (Measure.map_prod_map P P hm h.1.1.eval).symm
  have hd : IdentDistrib (g i) (g 0) (P.prod P) (P.prod P) := by
    refine ⟨(mn i).aemeasurable,(mn 0).aemeasurable,?_⟩
    rw [he,he,site_law h.1 h.1 i 0]
  exact (hd.comp (rowBill_meas u r T i)).lintegral_eq

lemma sum_rows (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) :
    let H := parentRecord N B R
    (∫⁻ z, fullBill u r T (H z.1,H z.2) ∂P.prod P) =
      ∫⁻ z, ∑' i, rowBill u r T i (H z.1,N z.2 0) ∂P.prod P := by
  intro H
  have hm : Measurable H := parentRecord_meas h hr
  have mf (i j : ℤ) : Measurable fun z : Ω × Ω => rowBill u r T i (H z.1,N z.2 j) :=
    (rowBill_meas u r T i).comp ((hm.comp measurable_fst).prodMk
      ((show Measurable (fun ω => N ω j) from h.1.1.eval).comp measurable_snd))
  have he (z : Ω × Ω) : fullBill u r T (H z.1,H z.2) =
      ∑' i, rowBill u r T i (H z.1,N z.2 i) := tsum_prod' (f:=entryBill u r T (H z.1,H z.2))
  simp_rw [he]
  rw [lintegral_tsum (fun i => (mf i i).aemeasurable),
      lintegral_tsum (fun i => (mf i 0).aemeasurable)]
  exact tsum_congr fun i => one_row_law h hr u r T i

end TetrominoDeposition.Cell
