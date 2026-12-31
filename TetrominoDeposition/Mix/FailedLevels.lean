/-
Le Chen. The cost of the largest failed level, for any event of
the clocks. No path enters here. The boxes are redrawn on the marked clocks, as in the
physical version (`Cell/SiteRedrawWeight.lean`). Book, Chapter 19, L:mix-a14, E:mix-22.
-/
module

public import TetrominoDeposition.Cell.SiteRedrawLevels
public import TetrominoDeposition.Cell.RedrawLargest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Cell Cell.SpatialTest Cell.BoxRedraw Cell.Competition

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

omit [IsProbabilityMeasure μ] in
lemma lintegral_event {f : Ω → ClockField} (hf : Measurable f) {G : Set ClockField}
    (hG : MeasurableSet G) :
    ∫⁻ w, G.indicator (1 : ClockField → ℝ≥0∞) (f w) ∂μ = μ {w | f w ∈ G} :=
  lintegral_indicator_one (hf hG)

/-- **The largest failed level.** The test of the level l reads the box S l × (a l, r]. Suppose
all tests above l pass. Then the event G lies in the event E₁ l of the clocks, a redraw of the box
l falls into the bad set D l with probability at most one half, and outside D l it carries E₁ l
into E l. So G together with a failure at the level 0 costs, at each level, twice the chance of a
failure times that of E l. The event G need not be measurable. -/
theorem failed_levels (h : MarkedClocks α μ N M) (S : ℕ → Set ℤ) (a : ℕ → Time) {r : Time}
    (har : ∀ l, a l ≤ r) {Φ D E₁ E : ℕ → Set ClockField} {G : Set Ω}
    (hΦ : ∀ l, IsLocal (strip (S l) (a l) r) (Φ l)) (hD : ∀ l, MeasurableSet (D l))
    (hE₁ : ∀ l, MeasurableSet (E₁ l)) (hE : ∀ l, MeasurableSet (E l))
    (hs : ∑' l, μ {w | clocksOf N M w ∈ Φ l} ≠ ⊤)
    (half : ∀ l, ∀ᵐ w ∂μ, (∀ l', l < l' → clocksOf N M w ∉ Φ l') →
      redrawChance μ N M (S l) (a l) r (D l) (clocksOf N M w) ≤ 1/2)
    (enter : ∀ l, ∀ᵐ w ∂μ, w ∈ G → (∀ l', l < l' → clocksOf N M w ∉ Φ l') →
      clocksOf N M w ∈ E₁ l)
    (step : ∀ l, ∀ᵐ w ∂(μ.prod μ), clocksOf N M w.1 ∈ E₁ l →
      (∀ l', l < l' → clocksOf N M w.1 ∉ Φ l') →
      redraw (S l) (a l) r (clocksOf N M w.1) (clocksOf N M w.2) ∉ D l →
      redraw (S l) (a l) r (clocksOf N M w.1) (clocksOf N M w.2) ∈ E l) :
    μ (G ∩ {w | clocksOf N M w ∈ Φ 0}) ≤
      ∑' l, 2 * (μ {w | clocksOf N M w ∈ Φ l} * μ {w | clocksOf N M w ∈ E l}) := by
  have m := clocks_meas h
  have mΦ (l) : MeasurableSet (Φ l) := IsLocal.measurableSet (hΦ l)
  refine (largest_failure μ (fun l => {w | clocksOf N M w ∈ Φ l}) G hs).trans
    (tsum_le_tsum fun l => ?_)
  let R : Set ClockField := {x | redrawChance μ N M (S l) (a l) r (D l) x ≤ 1/2}
  have mR : MeasurableSet R :=
    measurableSet_le (redrawChance_meas h (S l) (a l) r (hD l)) measurable_const
  let U : Set ClockField := {x | ∀ l', l < l' → x ∉ Φ l'}
  have mU : MeasurableSet U := by
    simp only [U, ofPred_forall]
    exact MeasurableSet.iInter fun l' => MeasurableSet.iInter fun _ => (mΦ l').compl
  have key := level_weight h (har l) (Φ := Φ l) (Q := R ∩ (U ∩ E₁ l)) (D := D l)
    (f := (E₁ l).indicator 1) (g := (E l).indicator 1) (measurable_one.indicator (hE₁ l))
    (measurable_one.indicator (hE l)) (mR.inter (mU.inter (hE₁ l))) (hD l) (hΦ l)
    (fun x hx => hx.1) (by
      filter_upwards [step l] with w hw hQ hn
      rw [indicator_of_mem hQ.2.2, indicator_of_mem (hw hQ.2.2 hQ.2.1 hn)]
      exact le_rfl)
  have mA : MeasurableSet ((Φ l ∩ (R ∩ (U ∩ E₁ l))) : Set ClockField) :=
    (mΦ l).inter (mR.inter (mU.inter (hE₁ l)))
  have eA : (Φ l ∩ (R ∩ (U ∩ E₁ l))) ∩ E₁ l = Φ l ∩ (R ∩ (U ∩ E₁ l)) :=
    inter_eq_left.2 fun x hx => hx.2.2.2
  rw [lintegral_event m (hE l), indicator_indicator, eA, lintegral_event m mA] at key
  refine (measure_mono_ae ?_).trans key
  filter_upwards [half l, enter l] with w hw he hx
  exact ⟨hx.1.2,hw hx.2,hx.2,he hx.1.1 hx.2⟩

end TetrominoDeposition.Mix
