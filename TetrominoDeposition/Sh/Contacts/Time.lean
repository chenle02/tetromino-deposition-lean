/-
Le Chen. T:sh-order. Pointwise contact time on a physical cut interval. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Price

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {n : Counts} {s t : Time} {A B : Sources} {h : ℝ}

/-- An interval of length 2h contains at most 2h+1 integer prices.
This includes h = 0 and an interval with no integer in it. -/
lemma price_sum_le (x : ℝ) (hh : 0 ≤ h) (f : ℤ → ℝ≥0∞) (K : ℝ≥0∞)
    (support : ∀ a, f a ≠ 0 → |(a : ℝ) - x| ≤ h) (bound : ∀ a, f a ≤ K) :
    ∑' a, f a ≤ ENNReal.ofReal (2 * h + 1) * K := by
  let W := Finset.Icc ⌈x - h⌉ ⌊x + h⌋
  have hcard : (W.card : ℝ) ≤ 2 * h + 1 := by
    unfold W
    rw [Int.card_Icc]
    by_cases he : 0 ≤ ⌊x + h⌋ + 1 - ⌈x - h⌉
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg he]
      push_cast
      linarith only [Int.floor_le (x + h), Int.le_ceil (x - h)]
    · rw [Int.toNat_of_nonpos (le_of_not_ge he), Nat.cast_zero]
      positivity
  have hzero (a : ℤ) (ha : a ∉ W) : f a = 0 := by
    by_contra hne
    have h₁ := abs_le.mp (support a hne)
    apply ha
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith
  rw [tsum_eq_sum hzero]
  refine (Finset.sum_le_sum (s := W) (fun a _ => bound a)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard) _

/-- Accumulated time for a single price over the physical interval (u,v]. -/
def atPrice (n : Counts) (t : Time) (A B : Sources) (a : ℤ) (h u v : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioc u v, {y : ℝ | Contact n t y.toNNReal A B a h}.indicator
    (fun _ => (1 : ℝ≥0∞)) z

/-- J_{<r} for r = t − s, since earlier ages have physical cut time above s. -/
def earlier (n : Counts) (t s : Time) (A B : Sources) (h : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, atPrice n t A B a h s t

lemma earlier_zero (n : Counts) (t : Time) (A B : Sources) (h : ℝ) :
    earlier n t 0 A B h = contactTime n t A B h := rfl

lemma earlier_le (n : Counts) (t s : Time) (A B : Sources) (h : ℝ) :
    earlier n t s A B h ≤ contactTime n t A B h :=
  tsum_le_tsum fun _ =>
    lintegral_mono_set (Ioc_subset_Ioc_left (NNReal.coe_nonneg s))

/-- The price centre uses the entire record and stays the same throughout
the interval. In particular the final R units of age cost at most (2h+1)R. -/
lemma interval_bound (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hA : A ≠ []) (hB : B ≠ []) (hh : 0 ≤ h) {u v : ℝ} (hv : v ≤ t) :
    ∑' a, atPrice n t A B a h u v ≤ ENNReal.ofReal (2 * h + 1) * ENNReal.ofReal (v - u) := by
  refine price_sum_le (classBest n t A - classBest n t B) hh _ _ ?_ ?_
  · intro a ha
    by_contra hnot
    apply ha
    apply le_bot_iff.mp
    unfold atPrice
    rw [show (⊥ : ℝ≥0∞) = ∫⁻ _z in Ioc u v, (0 : ℝ≥0∞) by simp]
    refine setLIntegral_mono' measurableSet_Ioc fun z hz => ?_
    have hno : ¬ Contact n t z.toNNReal A B a h :=
      fun e => hnot (e.price hp hs hn (Real.toNNReal_le_iff_le_coe.mpr (hz.2.trans hv)) hA hB)
    rw [indicator_of_notMem hno]
  · intro a
    unfold atPrice
    rw [← Real.volume_Ioc, ← one_mul (volume _), ← setLIntegral_const]
    exact lintegral_mono (indicator_le fun _ _ => le_rfl)

/-- The contact time up to t is at most (2h + 1) t, also at t = 0. No bound on the number or size
of offers. -/
lemma contactTime_le (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hA : A ≠ []) (hB : B ≠ []) (hh : 0 ≤ h) (t : Time) :
    contactTime n t A B h ≤ ENNReal.ofReal ((2 * h + 1) * t) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  simpa only [contactTime, atPrice, sub_zero] using interval_bound hp hs hn hA hB hh (u := 0) (v := (t : ℝ)) le_rfl

end TetrominoDeposition.Sh.Contacts
