/-
Le Chen. L:jar-price, T:line-variance. Pass from unclipped insertions to the limit of the
box gains. Use Cell/PaymentLimit for the one-box estimate and eventual coverage. Only the
success event needs measurability.
-/
module

public import TetrominoDeposition.LineVariance.AncestorGain.PriceTarget
public import TetrominoDeposition.Cell.PaymentLimit
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.LineVariance.AncestorGain

open Graphical EveryJar SelectedSpacing
open Cell.Competition (payment_limit price_indicator)

universe u

/-- Along a word with every threshold inside, clipping has no effect. This uses just the
definitions in EveryJar/ClockTarget.lean. -/
lemma inside_eq {a : ℤ} {L : ℕ} {s : JarState} {w : List JarLaunch}
    (hi : JarInside a L s w) : jarBoxWord a L s w = jarLineWord s w := by
  induction w generalizing s with
  | nil => rfl
  | cons z w ih =>
    have ht : JarInside a L (jarRead s z) w := by
      intro u y v e
      exact hi (z :: u) y v (by rw [e]; rfl)
    have hb := hi [] z w rfl
    simp only [List.foldl_nil] at hb
    rw [jarBoxWord,jarLineWord,ih ht]
    have he : jarBoxAssign a L (jarThreshold z.2 s.1 s.2) z.1 =
        jarAssign (jarThreshold z.2 s.1 s.2) z.1 := by
      cases z.1 with
      | some => rfl
      | none =>
        rw [jarBoxAssign,jarAssign,min_eq_left (by omega),max_eq_right hb.1]
    rw [he]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The exceptional set consists of successful insertions that are
worth less than one in the clipped box. It eventually disappears almost surely.
A measurable superset of the same mass suffices for each box. -/
lemma box_limit {E S : ℕ → Set Ω} {A : Set Ω} {r v : ℝ} {X : ℕ → Ω → ℝ}
    (hr : 0 ≤ r) (hm : ∀ q, MeasurableSet (S q))
    (hi : ∀ q, Integrable (X q) P ∧ ∀ ω, 0 ≤ X q ω)
    (hl : Tendsto (fun q => ∫ ω, X q ω ∂P) atTop (𝓝 v))
    (hpay : ∀ q, r * P.real (E q) ≤ P.real (S q))
    (hc : ∀ᵐ ω ∂P, ω ∈ A → ∀ᶠ q : ℕ in atTop, ω ∈ E q)
    (hg : ∀ᵐ ω ∂P, ∀ᶠ q : ℕ in atTop, ω ∈ S q → 1 ≤ X q ω) :
    r * P.real A ≤ v := by
  let bad := fun q => S q ∩ {ω | X q ω < 1}
  have hb (q : ℕ) : NullMeasurableSet (bad q) P :=
    (hm q).nullMeasurableSet.inter (nullMeasurableSet_lt (hi q).1.aemeasurable
      aemeasurable_const)
  choose F hsub hf heq using fun q => (hb q).exists_measurable_superset_ae_eq
  have ha : ∀ᵐ ω ∂P, ∀ q, ω ∈ F q → ω ∈ bad q :=
    ae_all_iff.mpr fun q => (heq q).subset
  have hf0 : Tendsto (fun q => P (F q)) atTop (𝓝 (P ∅)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty hf
    filter_upwards [hg,ha] with ω hw eq
    filter_upwards [hw] with q hq
    change ω ∈ F q ↔ False
    exact iff_false_intro fun h => (hq (eq q h).1).not_gt (eq q h).2
  have hz := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hf0
  have hz' : Tendsto (fun q => P.real (F q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,measure_empty,ENNReal.toReal_zero,measureReal_def] using hz
  have ht := hl.add hz'
  rw [add_zero] at ht
  refine payment_limit (P := P) hr ht hc fun q => (hpay q).trans ?_
  have hp := price_indicator (X q) (hi q).1 (hi q).2 zero_lt_one (S q) (F q)
    (fun ω hw hn => le_of_not_gt fun hlt => hn (hsub q ⟨hw,hlt⟩))
  simpa only [one_mul] using hp

end TetrominoDeposition.LineVariance.AncestorGain
