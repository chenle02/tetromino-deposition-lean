/-
Le Chen. The marked times, the failed tests and the short times, summed over the prices with
their weights. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.ContactMarks
public import TetrominoDeposition.Cell.PriceCountClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell.ContactTimes

open Graphical IncrementSupply FlatIncrements Competition PriceCounts ContactMarks

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {t : Time} {n : ℕ} {h : ℝ}

/-- The last contact times cost their length R at each price in the window. -/
theorem marks_price (hc : MarkedClocks α P N M) (ht : 1 ≤ (t:ℝ)) (hn : 1 ≤ n) (p : ℕ) {m : ℝ}
    (hm : m ≤ h) (hh : 1 ≤ h) (R : ℝ) :
    ∑' a : ℤ, weight p a * ∫⁻ s in Ioc (0:ℝ) t,
        P {ω | (clocksOf N M ω,s) ∈ lastTimes t n a m R} ≤
      ENNReal.ofReal R * ENNReal.ofReal (3*h * (1+h)^p * scale P N M t n p) := by
  have hy : (1:ℤ) ≤ n := by exact_mod_cast hn
  have hX := diff_meas hc ht n
  let E : ℤ → Set Ω := fun a => {ω | |(a:ℝ) - hX.mk _ ω| ≤ h}
  have hE : ∀ a, MeasurableSet (E a) := fun a =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub hX.measurable_mk))
      measurable_const
  have one : ∀ a : ℤ, ∫⁻ s in Ioc (0:ℝ) t,
      P {ω | (clocksOf N M ω,s) ∈ lastTimes t n a m R} ≤ ENNReal.ofReal R * P (E a) := by
    intro a
    let S : Set (Ω × ℝ) := {q | (clocksOf N M q.1,q.2) ∈ times t n a m} ∩ {q | q.1 ∈ E a}
    have hS : MeasurableSet S := (((clocks_meas hc).comp measurable_fst).prodMk measurable_snd
      (times_meas t n a m)).inter (measurable_fst (hE a))
    refine (setLIntegral_le_lintegral _ _).trans (le_trans (le_of_eq ?_)
      (LastAge.marked_time P hS (R := R) (hE a) fun q hq => hq.2))
    refine lintegral_congr fun s => measure_congr ?_
    filter_upwards [search_event hc.1,contact_window (t := t) hc hn,hX.ae_eq_mk] with ω h₁ h₂ h₃
    have e : {u | (clocksOf N M ω,u) ∈ times t n a m} = {u | (ω,u) ∈ S} := by
      ext u
      refine ⟨fun hu => ⟨hu,?_⟩,fun hu => hu.1⟩
      have k := (times_iff h₁.1 hy (M ω) a m hu.1).1 hu
      have := h₂ _ (Real.toNNReal_le_iff_le_coe.2 hu.1.2.le) a m k
      change |(a:ℝ) - hX.mk _ ω| ≤ h
      rw [← h₃]
      exact this.trans hm
    change (s ∈ LastAge.marked {u | (clocksOf N M ω,u) ∈ times t n a m} R) ↔
      (s ∈ LastAge.marked {u | (ω,u) ∈ S} R)
    rw [e]
  calc _ ≤ ∑' a : ℤ, ENNReal.ofReal R * (weight p a * P (E a)) :=
        tsum_le_tsum fun a => (mul_le_mul_right (one a) (weight p a)).trans_eq (mul_left_comm _ _ _)
    _ = ENNReal.ofReal R * ∑' a : ℤ, weight p a * P (E a) := ENNReal.tsum_mul_left
    _ ≤ _ := by
      gcongr
      refine events_price hc ht n p hh E (fun a => (hE a).nullMeasurableSet) ?_
      filter_upwards [hX.ae_eq_mk] with ω h₃ a ha
      rw [h₃]
      exact ha

/-- The direct count on a set A of times. -/
theorem short_price (hc : MarkedClocks α P N M) (ht : 1 ≤ (t:ℝ)) (hn : 1 ≤ n) (p : ℕ)
    (hh : 1 ≤ h) {A : Set ℝ} (hA : MeasurableSet A) (hAt : A ⊆ Ioc (0:ℝ) t) :
    ∑' a : ℤ, weight p a * ∫⁻ s in A,
        P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a h} ≤
      volume A * ENNReal.ofReal (3*h * (1+h)^p * scale P N M t n p) := by
  have hf : ∀ a : ℤ, AEMeasurable
      (fun s : ℝ => P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a h})
      (volume.restrict A) := fun a =>
    (contact_time_meas hc t hn a h).mono_measure (Measure.restrict_mono hAt le_rfl)
  calc _ = ∫⁻ s in A, ∑' a : ℤ, weight p a *
        P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a h} := by
        rw [lintegral_tsum fun a => (hf a).const_mul _]
        exact tsum_congr fun a => (lintegral_const_mul'' _ (hf a)).symm
    _ ≤ ∫⁻ _s in A, ENNReal.ofReal (3*h * (1+h)^p * scale P N M t n p) := by
        refine setLIntegral_mono' hA fun s hs => ?_
        have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr (hAt hs).2
        refine events_price hc ht n p hh _ (fun a => contact_null hc hst hn a h) ?_
        filter_upwards [contact_window (t := t) hc hn] with ω hω a ha
        exact hω _ hst a h ha
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- The failed tests: the sum over the radii of the contact times. -/
theorem failed_price (hc : MarkedClocks α P N M) (hn : 1 ≤ n) (p : ℕ) (A₀ : ℝ)
    (D : ℝ) (e : ℕ → ℝ≥0∞) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑' a : ℤ, weight p a * ∫⁻ s in Ioc (0:ℝ) t, ENNReal.ofReal A₀ * ∑' l : ℕ,
        (if Q l then e l * P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (D * 2^l)} else 0) =
      ENNReal.ofReal A₀ * ∑' l : ℕ,
        (if Q l then e l * contactTime P N M t n p (D * 2^l) else 0) := by
  have hf : ∀ (a : ℤ) (l : ℕ), AEMeasurable
      (fun s : ℝ => P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (D * 2^l)})
      (volume.restrict (Ioc (0:ℝ) t)) := fun a l => contact_time_meas hc t hn a _
  have inner : ∀ a : ℤ, ∫⁻ s in Ioc (0:ℝ) t, ENNReal.ofReal A₀ * ∑' l : ℕ,
        (if Q l then e l * P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (D * 2^l)} else 0) =
      ENNReal.ofReal A₀ * ∑' l : ℕ, (if Q l then e l * ∫⁻ s in Ioc (0:ℝ) t,
        P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (D * 2^l)} else 0) := by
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
  calc _ = ∑' a : ℤ, ENNReal.ofReal A₀ * ∑' l : ℕ, (if Q l then e l * (weight p a *
          ∫⁻ s in Ioc (0:ℝ) t,
            P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (D * 2^l)}) else 0) := by
        refine tsum_congr fun a => ?_
        rw [inner, mul_left_comm, ← ENNReal.tsum_mul_left (a := weight p a)]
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

omit [IsProbabilityMeasure P] in
/-- The contact time grows with the allowance. -/
lemma time_mono (p : ℕ) {h' : ℝ} (hh : h ≤ h') :
    contactTime P N M t n p h ≤ contactTime P N M t n p h' := by
  unfold contactTime
  refine tsum_le_tsum fun a => ?_
  gcongr with s
  intro hC
  have g : ∀ x : ℝ, ((x - h' : ℝ) : WithBot ℝ) ≤ ((x - h : ℝ) : WithBot ℝ) := fun x =>
    WithBot.coe_le_coe.2 (by linarith)
  exact ⟨(g _).trans hC.1,(g _).trans hC.2⟩

end TetrominoDeposition.Cell.ContactTimes
