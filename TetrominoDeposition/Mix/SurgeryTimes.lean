/-
Le Chen. The marked cuts cost their length R at each price in the window,
in sticky time. Book, Chapter 19, proof of L:mix-space.
-/
module

public import TetrominoDeposition.Mix.PriceClosure
public import TetrominoDeposition.Mix.SurgeryTarget
public import TetrominoDeposition.Cell.ContactTimes

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages Graphical Cell ContactMarks Competition

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T : ℝ} {m : ℕ}

/-- The points and cuts with contact at the price √α a and the sticky allowance h. -/
def touchSet (T : ℝ) (m : ℕ) (a : ℤ) (h : ℝ) : Set (S × ℝ) :=
  {q | (clocksOf X.N X.B q.1,q.2 / X.α) ∈ times (X.physical T) m a (h / X.d)}

lemma touchSet_meas (a : ℤ) (h : ℝ) : MeasurableSet (touchSet X T m a h) :=
  (((clocks_meas X.clocks).comp measurable_fst).prodMk (measurable_snd.div_const _))
    (times_meas _ _ _ _)

lemma touchSet_iff (hT : 0 ≤ T) (hm : 1 ≤ m) {ω : S} (hω : good (X.N ω)) (a : ℤ) (h : ℝ)
    {r : ℝ} : (ω,r) ∈ touchSet X T m a h ↔ r ∈ Ioo 0 T ∧ ω ∈ touches X T r m a h := by
  have hy : (1:ℤ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < X.α := X.pos
  have e : r / X.α ∈ Ioo (0:ℝ) (X.physical T) ↔ r ∈ Ioo 0 T := by
    rw [physical_cast X hT, mem_Ioo, mem_Ioo, div_lt_div_iff_of_pos_right hp]
    exact and_congr_left' (div_pos_iff_of_pos_right hp)
  constructor
  · intro hu
    have h0 : r / X.α ∈ Ioo (0:ℝ) (X.physical T) := hu.1
    exact ⟨e.1 h0,(times_iff hω hy (X.B ω) a _ h0).1 hu⟩
  · rintro ⟨h0,hu⟩
    exact (times_iff hω hy (X.B ω) a _ (e.2 h0)).2 hu

/-- The chance that r is one of the marked cuts. -/
def markLaw (T : ℝ) (m : ℕ) (a : ℤ) (h R r : ℝ) : ℝ≥0∞ :=
  X.law {ω | r ∈ LastAge.marked {u | (ω,u) ∈ touchSet X T m a h} R}

lemma markLaw_meas (a : ℤ) (h R : ℝ) : Measurable (markLaw X T m a h R) :=
  measurable_measure_prodMk_right (LastAge.marked_meas (touchSet_meas X a h) R)

lemma last_le_mark (hT : 0 ≤ T) (hm : 1 ≤ m) (a : ℤ) (h R : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    X.law (lastTouches X T r m a h R) ≤ markLaw X T m a h R r := by
  refine measure_mono_ae ?_
  filter_upwards [search_event X.clocks.1] with ω hω hl
  refine LastAge.mem_marked ((touchSet_iff X hT hm hω.1 a h).2 ⟨hr,hl.1⟩) fun u hu => ?_
  obtain ⟨h0,h1⟩ := (touchSet_iff X hT hm hω.1 a h).1 hu
  by_contra hn
  exact hl.2 u h0.1 (not_le.1 hn) h1

/-- Summed over the prices, the marked cuts cost R times E:mix-7. -/
lemma mark_cost (hT : X.α ≤ T) (hm : 1 ≤ m) (p : ℕ) {h : ℝ} (hh : 0 ≤ h) (R : ℝ) :
    ∑' a, priceWeight X p a * ∫⁻ r in Ioc 0 T, markLaw X T m a h R r ≤
      ENNReal.ofReal R *
        ENNReal.ofReal ((2*h + X.d) * (1+h)^p * priceMoment X T m p) := by
  have hT0 : 0 ≤ T := X.pos.le.trans hT
  have hY := gap_meas X hT m
  let E : ℤ → Set S := fun a => {ω | |X.d * a - hY.mk _ ω| ≤ h}
  have hE : ∀ a, MeasurableSet (E a) := fun a =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub hY.measurable_mk))
      measurable_const
  have one : ∀ a : ℤ, ∫⁻ r in Ioc 0 T, markLaw X T m a h R r ≤
      ENNReal.ofReal R * X.law (E a) := by
    intro a
    let G : Set (S × ℝ) := touchSet X T m a h ∩ {q | q.1 ∈ E a}
    have hG : MeasurableSet G := (touchSet_meas X a h).inter (measurable_fst (hE a))
    refine (setLIntegral_le_lintegral _ _).trans (le_trans (le_of_eq ?_)
      (LastAge.marked_time X.law hG (R := R) (hE a) fun q hq => hq.2))
    refine lintegral_congr fun r => measure_congr ?_
    filter_upwards [search_event X.clocks.1, touch_window (T := T) X hm, hY.ae_eq_mk]
      with ω h₁ h₂ h₃
    have e : {u | (ω,u) ∈ touchSet X T m a h} = {u | (ω,u) ∈ G} := by
      ext u
      refine ⟨fun hu => ⟨hu,?_⟩,fun hu => hu.1⟩
      obtain ⟨h4,h5⟩ := (touchSet_iff X hT0 hm h₁.1 a h).1 hu
      change |X.d * a - hY.mk _ ω| ≤ h
      rw [← h₃]
      exact h₂ u h4.2.le a h h5
    change (r ∈ LastAge.marked {u | (ω,u) ∈ touchSet X T m a h} R) ↔
      (r ∈ LastAge.marked {u | (ω,u) ∈ G} R)
    rw [e]
  calc _ ≤ ∑' a : ℤ, ENNReal.ofReal R * (priceWeight X p a * X.law (E a)) :=
        tsum_le_tsum fun a =>
          (mul_le_mul_right (one a) (priceWeight X p a)).trans_eq (mul_left_comm _ _ _)
    _ = ENNReal.ofReal R * ∑' a : ℤ, priceWeight X p a * X.law (E a) := ENNReal.tsum_mul_left
    _ ≤ _ := by
      gcongr
      refine events_cost X hT m p hh E (fun a => (hE a).nullMeasurableSet) ?_
      filter_upwards [hY.ae_eq_mk] with ω h₃ a ha
      rw [h₃]
      exact ha

/-- The cuts with at most R of time left, counted directly. -/
lemma surgery_short (hT : X.α ≤ T) (hm : 1 ≤ m) (p : ℕ) {h : ℝ} (hh : 0 ≤ h) {A : Set ℝ}
    (hA : MeasurableSet A) (hAT : A ⊆ Ioc 0 T) :
    ∑' a, priceWeight X p a * ∫⁻ r in A, X.law (touches X T r m a h) ≤
      volume A * ENNReal.ofReal ((2*h + X.d) * (1+h)^p * priceMoment X T m p) := by
  have hT0 : 0 ≤ T := X.pos.le.trans hT
  have hf : ∀ a : ℤ, AEMeasurable (fun r : ℝ => X.law (touches X T r m a h))
      (volume.restrict A) := fun a =>
    (touch_meas X hT0 hm a h).mono_measure (Measure.restrict_mono hAT le_rfl)
  calc _ = ∫⁻ r in A, ∑' a : ℤ, priceWeight X p a * X.law (touches X T r m a h) := by
        rw [lintegral_tsum fun a => (hf a).const_mul _]
        exact tsum_congr fun a => (lintegral_const_mul'' _ (hf a)).symm
    _ ≤ ∫⁻ _r in A, ENNReal.ofReal ((2*h + X.d) * (1+h)^p * priceMoment X T m p) := by
        refine setLIntegral_mono' hA fun r hr => ?_
        refine events_cost X hT m p hh _ (fun a => touch_null X hm (hAT hr).2 a h) ?_
        filter_upwards [touch_window (T := T) X hm] with ω hω a ha
        exact hω r (hAT hr).2 a h ha
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- The failed tests: the sum over the radii of the times near a tie. -/
lemma failed_cost (hT : 0 ≤ T) (hm : 1 ≤ m) (p : ℕ) (A₀ D : ℝ) (e : ℕ → ℝ≥0∞) (Q : ℕ → Prop)
    [DecidablePred Q] :
    ∑' a : ℤ, priceWeight X p a * ∫⁻ r in Ioc 0 T, ENNReal.ofReal A₀ * ∑' l : ℕ,
        (if Q l then e l * X.law (touches X T r m a (D * 2^l)) else 0) =
      ENNReal.ofReal A₀ * ∑' l : ℕ,
        (if Q l then e l * touchTime X T m p (D * 2^l) else 0) := by
  have hf : ∀ (a : ℤ) (l : ℕ), AEMeasurable
      (fun r : ℝ => X.law (touches X T r m a (D * 2^l))) (volume.restrict (Ioc 0 T)) :=
    fun a l => touch_meas X hT hm a _
  have inner : ∀ a : ℤ, ∫⁻ r in Ioc 0 T, ENNReal.ofReal A₀ * ∑' l : ℕ,
        (if Q l then e l * X.law (touches X T r m a (D * 2^l)) else 0) =
      ENNReal.ofReal A₀ * ∑' l : ℕ, (if Q l then e l * ∫⁻ r in Ioc 0 T,
        X.law (touches X T r m a (D * 2^l)) else 0) := by
    intro a
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum fun l => ?_]
    · congr 1
      refine tsum_congr fun l => ?_
      split
      · exact lintegral_const_mul'' _ (hf a l)
      · exact lintegral_zero
    · split
      · exact (hf a l).const_mul _
      · exact aemeasurable_const
  calc _ = ∑' a : ℤ, ENNReal.ofReal A₀ * ∑' l : ℕ, (if Q l then e l * (priceWeight X p a *
          ∫⁻ r in Ioc 0 T, X.law (touches X T r m a (D * 2^l))) else 0) := by
        refine tsum_congr fun a => ?_
        rw [inner, mul_left_comm, ← ENNReal.tsum_mul_left (a := priceWeight X p a)]
        congr 1
        refine tsum_congr fun l => ?_
        split
        · exact mul_left_comm _ _ _
        · exact mul_zero _
    _ = _ := by
        rw [ENNReal.tsum_mul_left, tsum_comm]
        congr 1
        refine tsum_congr fun l => ?_
        split
        · rw [ENNReal.tsum_mul_left]
          rfl
        · exact tsum_zero

end TetrominoDeposition.Mix
