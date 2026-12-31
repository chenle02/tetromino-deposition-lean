/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/PriceRead.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.PriceNorm

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma at_cut_null (hc : Clocks P N) (t : Time) {r : ℝ} (hr : r ∈ Ioc 0 (t:ℝ))
    (n : ℕ) (a : ℤ) (h : ℝ) :
    NullMeasurableSet {w | contact (N w) t r.toNNReal n a h} P := by
  obtain ⟨E,mE,hE⟩ := IntegerContacts.contact_reader pathMaxima scoreMaxima t [(0,0)] [(n,(a:ℝ)/4)] 0 h
  refine ((hc.1.prodMk (measurable_const (a := r))) mE).nullMeasurableSet.congr ?_
  filter_upwards [(depth_and_good hc).2] with w hw
  exact hE _ hw r hr

/-- The product reader controls the order of integration. At individual
times the indicator integral recovers the actual contact probability. -/
lemma duration_eq (hc : Clocks P N) (t : Time) (n p : ℕ) (h : ℝ) :
    duration P N t n p h =
      ∫⁻ w, ∑' a : ℤ, weight p a * IntegerContacts.atPrice (N w) t [(0,0)] [(n,(a:ℝ)/4)] 0 h 0 t ∂P := by
  let μ := volume.restrict (Ioc (0:ℝ) (t:ℝ))
  let f := fun (a : ℤ) (w : Ω) (r : ℝ) =>
    {s : ℝ | contact (N w) t s.toNNReal n a h}.indicator (fun _ => (1:ℝ≥0∞)) r
  have hm (a : ℤ) : AEMeasurable (Function.uncurry (f a)) (P.prod μ) :=
    aemeasurable_one.indicator₀
      (IntegerContacts.contact_null pathMaxima scoreMaxima hc t [(0,0)] [(n,(a:ℝ)/4)] h 0)
  have mm (a : ℤ) : AEMeasurable (fun w => weight p a * ∫⁻ r, f a w r ∂μ) P :=
    (hm a).lintegral_prod_right'.const_mul _
  change _ = ∫⁻ w, ∑' a, weight p a * ∫⁻ r, f a w r ∂μ ∂P
  rw [lintegral_tsum mm]
  refine tsum_congr fun a => ?_
  rw [lintegral_const_mul' (weight p a) _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (f := f a) (hm a)]
  refine congrArg (weight p a * ·) (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (lintegral_indicator_one₀ (at_cut_null hc t hr n a h)).symm

/-- Absorb the full quarter-price into the offer on the right. -/
lemma quarter_contact (x : Counts) (t s : Time) (n : ℕ) (a : ℤ) (h : ℝ) :
    Contacts.Contact x t s [(0,0)] [(n,0)] a h ↔ contact x t s n a h := by
  have eq : Contacts.priced x t s [(0,0)] [(n,0)] a = arrival x t s n a := by
    funext i
    simp [arrival,Contacts.priced,Contacts.arrival,IntegerContacts.priced,
      IntegerContacts.arrivalScore]
  simp only [Contacts.Contact,contact,IntegerContacts.Contact,Contacts.total,
    IntegerContacts.total,Contacts.Opposite,IntegerContacts.opposite,eq,arrival]

lemma quarter_time (x : Counts) (t : Time) (n : ℕ) (h : ℝ) :
    Contacts.time x t [(0,0)] [(n,0)] h =
      ∑' a : ℤ, IntegerContacts.atPrice x t [(0,0)] [(n,(a:ℝ)/4)] 0 h 0 t := by
  simp only [Contacts.time,quarter_contact,contact,IntegerContacts.atPrice]

/-- A price that occurs at any time in the window lies within h of X. -/
lemma record_bound {x : Counts} (hx : good x) (t : Time) (n p : ℕ) {h : ℝ} (hh : 1 ≤ h) :
    (∑' a : ℤ, weight p a * IntegerContacts.atPrice x t [(0,0)] [(n,(a:ℝ)/4)] 0 h 0 t) ≤
      ENNReal.ofReal ((1+h)^p) * (ENNReal.ofReal
        ((1 + |BarTest.free x t 0 - BarTest.free x t n|)^p) *
          Contacts.time x t [(0,0)] [(n,0)] h) := by
  let X := BarTest.free x t 0 - BarTest.free x t n
  let F := fun a : ℤ => IntegerContacts.atPrice x t [(0,0)] [(n,(a:ℝ)/4)] 0 h 0 t
  rw [quarter_time]
  change (∑' a, weight p a * F a) ≤
    ENNReal.ofReal ((1+h)^p) * (ENNReal.ofReal ((1+|X|)^p) * ∑' a, F a)
  rw [← mul_assoc, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases hz : F a = 0
  · rw [hz, mul_zero, mul_zero]
  have ha : |(a:ℝ)/4 - X| ≤ h := by
    by_contra hn
    apply hz
    apply le_bot_iff.mp
    unfold F IntegerContacts.atPrice
    rw [show (⊥ : ℝ≥0∞) = ∫⁻ _r in Ioc (0:ℝ) (t:ℝ), (0:ℝ≥0∞) by simp]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have he : ¬ contact x t r.toNNReal n a h :=
      fun e => hn (price_range hx (Real.toNNReal_le_iff_le_coe.mpr hr.2) e)
    rw [indicator_of_notMem he]
  refine mul_le_mul_left ?_ _
  unfold weight
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (by positivity)
  have he := abs_sub_abs_le_abs_sub ((a:ℝ)/4) X
  nlinarith [abs_nonneg X]

lemma duration_le (hc : Clocks P N) (t : Time) (n p : ℕ) {h : ℝ} (hh : 1 ≤ h) :
    duration P N t n p h ≤ ENNReal.ofReal ((1+h)^p) *
      ∫⁻ w, ENNReal.ofReal ((1 + |Ties.diff N t n w|)^p) *
        Contacts.time (N w) t [(0,0)] [(n,0)] h ∂P := by
  rw [duration_eq hc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [(depth_and_good hc).2] with w hw
  exact record_bound hw t n p hh

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
