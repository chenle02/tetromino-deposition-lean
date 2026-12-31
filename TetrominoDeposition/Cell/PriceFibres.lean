/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.BoundedTrials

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

lemma compare_trials (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (Λ : Finset ℤ) (δ : unitInterval) (u : ℝ) (hrt : r ≤ T) :
    let H := parentRecord N B R
    let Q := P.prod (fieldLaw δ)
    let J := fun ω => readBox Λ r T (N ω)
    let S := fun z : Ω × TrialField => boxStop δ u r T (H z.1) (J z.1) z.2
    let A := fun z : Ω × TrialField => accelerated δ u r T (H z.1) (J z.1) z.2
    ∀ m : ℝ, ∀ F : ParentHistory → ℝ, Measurable F → (∀ p, 0 ≤ F p ∧ F p ≤ m) →
      Integrable (F ∘ A) Q ∧
      (∫ z, F (A z) ∂Q) ≤ 4 * (∫ ω, F (H ω) ∂P) ∧
      (∫ z, S z ∂Q) ≤ 96*(δ:ℝ)^2*((T:ℝ)-r) := by
  intro H Q J S A m F mf hf
  let O := fun z => (splitPair H z).1
  let C := fun z : Ω × TrialField => ordinaryCost u r T (H z.1) (J z.1) z.2
  have hd : IdentDistrib O H Q P := ordinary_distribution h hr δ
  obtain ⟨_,ms,ma⟩ := clock_readers h hr Λ δ u r T
  obtain ⟨hc,he⟩ := cost_bound h hr Λ δ u hrt
  have hs : Integrable S Q := stop_integrable ms
  have ho : Integrable (F ∘ O) Q := bounded_test hd.aemeasurable_fst mf hf
  have ha : Integrable (F ∘ A) Q := bounded_test ma mf hf
  have hfib : ∀ᵐ ω ∂P,
      (∫ x, (F ∘ A) (ω,x) ∂fieldLaw δ) ≤ 4 * (∫ x, (F ∘ O) (ω,x) ∂fieldLaw δ) ∧
      (∫ x, S (ω,x) ∂fieldLaw δ) ≤ 16*(δ:ℝ)^2 * (∫ x, C (ω,x) ∂fieldLaw δ) := by
    filter_upwards [(depth_and_good h.1).2,ho.prod_right_ae,ha.prod_right_ae,
      hc.prod_right_ae,hs.prod_right_ae] with ω hw h₁ h₂ h₃ h₄
    have hj : chronology Λ r T (H ω).1.1 (J ω) := (readBox_spec hw Λ r T _).mpr rfl
    let G := fun K => F (maskedHistory (H ω) K true)
    exact (fieldBounds δ (J ω)).2.2 _ _ _ _ h₁ h₂ h₃ h₄
      (box_representation (p:=H ω) hj hw δ u G (fun K => (hf _).1))
  refine ⟨ha,?_,price_of_stop hs hc he (hfib.mono fun _ e => e.2)⟩
  have hi := compare_fibres ha ho (c:=4) (hfib.mono fun _ e => e.1)
  rw [(hd.comp mf).integral_eq] at hi
  exact hi

end TetrominoDeposition.Cell
