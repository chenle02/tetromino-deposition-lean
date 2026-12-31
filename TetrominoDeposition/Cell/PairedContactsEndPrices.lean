/-
Le Chen. The price sum on a contact at one launch time. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PairedContactsEndSites

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements Competition

universe u

namespace PairedEnd

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {m : Counts} {s t : Time} {y a i : ℤ} {h : ℝ}

private def window (X h : ℝ) := Finset.Icc ⌈X-h⌉ ⌊X+h⌋

private lemma card_window (X : ℝ) (hh : 1 ≤ h) : ((window X h).card : ℝ) ≤ 3*h := by
  rw [window, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg]
  · push_cast
    linarith [Int.floor_le (X+h), Int.le_ceil (X-h)]
  · have h' : (⌈X-h⌉ : ℤ) ≤ ⌊X+h⌋ :=
      Int.le_floor.mpr (by linarith [Int.ceil_lt_add_one (X-h)])
    omega

lemma price_sum (X : ℝ) (hh : 1 ≤ h) (p : ℕ) (G : ℤ → ℝ≥0∞) (K : ℝ≥0∞)
    (support : ∀ a, G a ≠ 0 → |(a:ℝ) - X| ≤ h) (cap : ∀ a, G a ≤ K) :
    ∑' a, weight p a * G a ≤
      ENNReal.ofReal (3*h * (1+h)^p) * (ENNReal.ofReal ((1+|X|)^p) * K) := by
  have hw : ∀ a : ℤ, a ∈ window X h ↔ |(a:ℝ) - X| ≤ h := by
    intro a
    rw [window, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  rw [tsum_eq_sum (s := window X h) (fun a ha => by
    rw [show G a = 0 by by_contra hn; exact ha ((hw a).mpr (support a hn)), mul_zero])]
  let W := ENNReal.ofReal ((1+h)^p) * ENNReal.ofReal ((1+|X|)^p)
  refine le_trans (b := ∑ _a ∈ window X h, W * K) (Finset.sum_le_sum ?_) ?_
  · intro a ha
    apply mul_le_mul' _ (cap a)
    unfold IncrementSupply.weight W
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by positivity)
    have hx := abs_sub_abs_le_abs_sub (a:ℝ) X
    nlinarith [(hw a).mp ha, abs_nonneg X]
  · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (card_window X hh)) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3*h)]
    unfold W
    ring

omit [MeasurableSpace Ω] in
/-- The contribution at one price is supported on the price window. -/
lemma site_price {w : Ω} (hm : good (N w)) (hst : s ≤ t) (hy : 1 ≤ y) (a : ℤ) (h : ℝ) :
    (∑' i, eventInd (Counted i h) N M t y a s w) ≠ 0 →
      |(a:ℝ) - (rest (N w) (marks (M w)) t 0 - rest (N w) (marks (M w)) t y)| ≤ h := by
  intro hn
  apply price_range hm hst (M w) hy
  by_contra hc
  apply hn
  refine tsum_eq_zero_iff.mpr fun i => indicator_of_notMem (fun hi => hc ?_) _
  exact (near_contact hm hst (marks (M w)) y a h).mp hi.1

omit [MeasurableSpace Ω] in
lemma site_cap {w : Ω} (hm : good (N w)) (hst : s ≤ t) (y a : ℤ) (h : ℝ) :
    (∑' i, eventInd (Counted i h) N M t y a s w) ≤
      (FixedCount.count (N w) (marks (M w)) t s 0 h : ℝ≥0∞) +
        FixedCount.count (N w) (marks (M w)) t s y h := by
  have hf := near_finite hm hst (marks (M w)) y a h
  have hh := worth_eq (joint_best hm hst (marks (M w)) y a)
  rw [tsum_eq_sum (s := hf.toFinset) (fun i hi => by
    refine indicator_of_notMem (fun he => hi ?_) _
    rw [Finite.mem_toFinset]
    have ht := he.2
    rw [hh] at ht
    exact ht)]
  refine le_trans (b := ∑ _i ∈ hf.toFinset, (1:ℝ≥0∞)) (Finset.sum_le_sum ?_) ?_
  · intro i _
    classical
    simp only [eventInd, indicator_apply, Pi.one_apply]
    split <;> simp
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_add, Nat.cast_le,
      ← ncard_eq_toFinset_card _ hf]
    exact near_le hm hst (marks (M w)) y a h

lemma countAt_price (hc : MarkedClocks α μ N M) (hst : s ≤ t) (n : ℕ) (hn : 1 ≤ n)
    (p : ℕ) (hh : 1 ≤ h) :
    ∑' a, weight p a * countAt μ N M t n a h s ≤
      ∫⁻ w, ENNReal.ofReal (3*h * (1+h)^p) *
        (ENNReal.ofReal ((1 + |diff N M t n w|)^p) *
        ((FixedCount.count (N w) (marks (M w)) t s 0 h : ℝ≥0∞) +
          FixedCount.count (N w) (marks (M w)) t s n h)) ∂μ := by
  have hy : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  let g := fun a i => eventInd (Counted i h) N M t n a s
  have hm : ∀ a i, AEMeasurable (g a i) μ :=
    fun a i => event_meas (counted_local i h) hc hst n hy a
  have eq : ∀ a, weight p a * countAt μ N M t n a h s =
      ∫⁻ w, weight p a * ∑' i, g a i w ∂μ := by
    intro a
    rw [lintegral_const_mul'' _ (AEMeasurable.tsum (hm a)), lintegral_tsum (hm a),
      count_sum hc hst n hy]
  simp_rw [eq]
  rw [← lintegral_tsum (fun a => (AEMeasurable.tsum (hm a)).const_mul (weight p a))]
  apply lintegral_mono_ae
  filter_upwards [search_event hc.1] with w hw
  exact price_sum _ hh p _ _ (fun a => site_price hw.1 hst hy a h)
    (fun a => site_cap hw.1 hst n a h)

end PairedEnd

end TetrominoDeposition.Cell
