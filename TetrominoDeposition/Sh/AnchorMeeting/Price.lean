/-
Le Chen. T:sh-order. Stopping cost and bounded tests. Book, Chapters 13 and 20. Adapted from
Cell.ClockCost, BoundedTrials and PriceFibres. Cell.Retention.fieldBounds is applied to a finite
schedule only.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.MeanBill
public import TetrominoDeposition.Sh.AnchorMeeting.Charge

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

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
      have hj : Schedule Λ r T (H ω).1.1 (J ω) := (readBox_spec hw Λ r T _).mpr rfl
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

lemma stop_integrable {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {A : S → ParentHistory} {J : S → List Slot} {X : S → TrialField}
    (hm : AEMeasurable (fun z => boxStop δ u r T (A z) (J z) (X z)) Q) :
    Integrable (fun z => boxStop δ u r T (A z) (J z) (X z)) Q := by
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with z
  unfold boxStop
  split <;> simp

/-- Apply the finite comparison on each candidate history. The
ordinary stream has its original law by independent thinning. -/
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
    have hj : Schedule Λ r T (H ω).1.1 (J ω) := (readBox_spec hw Λ r T _).mpr rfl
    let G := fun K => F (maskedHistory (H ω) K true)
    exact (fieldBounds δ (J ω)).2.2 _ _ _ _ h₁ h₂ h₃ h₄
      (box_representation (p:=H ω) hj hw δ u G (fun K => (hf _).1))
  refine ⟨ha,?_,price_of_stop hs hc he (hfib.mono fun _ e => e.2)⟩
  have hi := compare_fibres ha ho (c:=4) (hfib.mono fun _ e => e.1)
  rw [(hd.comp mf).integral_eq] at hi
  exact hi

end TetrominoDeposition.Sh.Meeting.Box
