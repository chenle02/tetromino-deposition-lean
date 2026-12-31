/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.IndependentBills
public import TetrominoDeposition.Cell.SelectedBox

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

lemma cost_upper (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (Λ : Finset ℤ) (δ : unitInterval) (u : ℝ) (hrt : r ≤ T) :
    let H := parentRecord N B R
    let Q := P.prod (fieldLaw δ)
    let J := fun ω => readBox Λ r T (N ω)
    let C := fun z : Ω × TrialField => ordinaryCost u r T (H z.1) (J z.1) z.2
    (∫⁻ z, ENNReal.ofReal (C z) ∂Q) ≤ 6 * (↑(T-r) : ℝ≥0∞) := by
  intro H Q J C
  have hm : AEMeasurable C Q := (clock_readers h hr Λ δ u r T).1
  let G := fullBill u r T ∘ splitPair H
  obtain ⟨mg,hg⟩ := actual_bill h hr δ u hrt
  calc
    _ ≤ 2 * ∫⁻ z, G z ∂Q := by
      rw [lintegral_prod _ hm.ennreal_ofReal,lintegral_prod _ mg,
        ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono_ae ?_
      filter_upwards [(depth_and_good h.1).2] with ω hw
      have hj : chronology Λ r T (H ω).1.1 (J ω) := (readBox_spec hw Λ r T _).mpr rfl
      exact hj.mean_le (p:=H ω) hw u δ
    _ = _ := by rw [hg,← mul_assoc]; norm_num

lemma cost_bound (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (Λ : Finset ℤ) (δ : unitInterval) (u : ℝ) (hrt : r ≤ T) :
    let H := parentRecord N B R
    let Q := P.prod (fieldLaw δ)
    let J := fun ω => readBox Λ r T (N ω)
    let C := fun z : Ω × TrialField => ordinaryCost u r T (H z.1) (J z.1) z.2
    Integrable C Q ∧ (∫ z, C z ∂Q) ≤ 6*((T:ℝ)-r) := by
  intro H Q J C
  have hm : AEMeasurable C Q := (clock_readers h hr Λ δ u r T).1
  have hn : 0 ≤ᵐ[Q] C := Eventually.of_forall fun z => Nat.cast_nonneg _
  have he := cost_upper h hr Λ δ u hrt
  have hf : 6 * (↑(T-r) : ℝ≥0∞) ≠ ∞ := by finiteness
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
    (ne_top_of_le_ne_top hf he),?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofNat,
    NNReal.coe_sub hrt] using ENNReal.toReal_mono hf he

end TetrominoDeposition.Cell
