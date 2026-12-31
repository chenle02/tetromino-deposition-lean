/-
Le Chen. The last lines of L:mix-n-g02. Step 1 and the two halves of
`Mix/SetGainSplitTarget.lean` give the gain for every set of prices. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PriceStart
public import TetrominoDeposition.Mix.SetGainSplitTarget
public import TetrominoDeposition.Cell.ExpectedPowers
public import TetrominoDeposition.Cell.LimitGain

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)
open Cell

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma call_scaled (T : ℝ) (m : ℕ) (a : ℤ) : priceCall X T m (X.d * a) =
    X.d * Competition.hinge X.law X.N X.B (X.physical T) m 0 a := by
  rw [priceCall, Competition.hinge, ← integral_const_mul]
  congr 1
  funext ω
  have flat (y : ℤ) : X.score 0 T 0 y ω = X.d *
      lineScore (X.N ω) (marks (X.B ω)) y (initialWindow (X.physical T)) .output 0 -
        X.drift * T := by
    have hw : X.slab 0 T = initialWindow (X.physical T) := by
      apply Subtype.ext
      simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]
    rw [Diagram.score, hw, zero_div]
  have e : priceGap X T m ω = X.d * Competition.diffScore X.N X.B (X.physical T) m 0 ω := by
    rw [priceGap, flat, flat, Competition.diffScore]
    simp only [scoreFromZero, Function.comp_apply]
    ring
  rw [e, ← mul_sub, mul_max_of_nonneg _ _ (show 0 ≤ X.d from Real.sqrt_nonneg _),
    mul_zero]

lemma gain_scaled (T : ℝ) (m : ℕ) (a : ℤ) : callGain X T m a =
    X.d * Competition.tieCost X.law X.N X.B (X.physical T) m a := by
  rw [callGain, call_scaled, call_scaled, Competition.tieCost]
  push_cast
  ring

lemma call_nonneg (T : ℝ) {m : ℕ} (hm : 1 ≤ m) (a : ℤ) : 0 ≤ callGain X T m a := by
  rw [gain_scaled]
  exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr
    (Competition.hinge_increasing X.clocks _ (by exact_mod_cast hm) 0 a))

lemma gain_summable (T : ℝ) (m : ℕ) : Summable (callGain X T m) := by
  rw [show callGain X T m = fun a => _ from funext (gain_scaled X T m)]
  exact (Competition.tie_sum X.clocks _ _).summable.mul_left _

/-- The bookkeeping of the last lines, for one model. -/
lemma split_bound {q δ : ℝ} (hq : 0 < q) (hδ : 0 ≤ δ) {T : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {I : ℤ → ℝ≥0∞}
    (h1 : ∀ a : ℤ, ENNReal.ofReal q * X.law (meetNear X T m a) ≤
      ENNReal.ofReal (callGain X T m a) + ENNReal.ofReal q * (2 * I a))
    (h2 : ENNReal.ofReal X.d * ∑' a : ℤ, I a ≤ ENNReal.ofReal δ) (A : Set ℤ) :
    ENNReal.ofReal X.d * ∑' a : A, X.law (meetNear X T m a) ≤
      ENNReal.ofReal ((X.d * ∑' a : A, callGain X T m a) / q + 2 * δ) := by
  have hd : 0 ≤ X.d := Real.sqrt_nonneg _
  have g0 := call_nonneg X T hm
  have q0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hs : ENNReal.ofReal X.d * ∑' a : A, ENNReal.ofReal (callGain X T m a) =
      ENNReal.ofReal (X.d * ∑' a : A, callGain X T m a) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a : A => g0 a)
      ((gain_summable X T m).subtype (· ∈ A)), ← ENNReal.ofReal_mul hd]
  have hI : ENNReal.ofReal X.d * ∑' a : A, I a ≤ ENNReal.ofReal δ :=
    (mul_le_mul_right (tsum_comp_le_tsum_of_injective Subtype.val_injective I) _).trans h2
  have main : ENNReal.ofReal q * (ENNReal.ofReal X.d * ∑' a : A, X.law (meetNear X T m a)) ≤
      ENNReal.ofReal q *
        ENNReal.ofReal ((X.d * ∑' a : A, callGain X T m a) / q + 2 * δ) := by
    calc _ = ENNReal.ofReal X.d * ∑' a : A, ENNReal.ofReal q * X.law (meetNear X T m a) := by
          rw [ENNReal.tsum_mul_left]; ring
      _ ≤ ENNReal.ofReal X.d * ∑' a : A, (ENNReal.ofReal (callGain X T m a) +
            ENNReal.ofReal q * (2 * I a)) :=
          mul_le_mul_right (tsum_le_tsum fun a : A => h1 a) _
      _ = ENNReal.ofReal (X.d * ∑' a : A, callGain X T m a) +
            ENNReal.ofReal q * (2 * (ENNReal.ofReal X.d * ∑' a : A, I a)) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_add, hs]; ring
      _ ≤ ENNReal.ofReal (X.d * ∑' a : A, callGain X T m a) +
            ENNReal.ofReal q * (2 * ENNReal.ofReal δ) := by gcongr
      _ = _ := by
          have h0 : 0 ≤ X.d * ∑' a : A, callGain X T m a :=
            mul_nonneg hd (tsum_nonneg fun a => g0 a)
          rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_mul hq.le,
            ← ENNReal.ofReal_add h0 (by positivity)]
          congr 1
          field_simp
  exact (ENNReal.mul_le_mul_iff_right q0 ENNReal.ofReal_ne_top).mp main

/-- The two halves give L:mix-n-g02. -/
theorem setGainSplit : SetGainSplit.{v} := by
  intro hG hR ε hε
  let w : ℝ := min (1/16) (ε/40)
  have hw : 0 < w := lt_min (by norm_num) (by positivity)
  have w1 : w ≤ 1/16 := min_le_left _ _
  have w2 : w ≤ ε/40 := min_le_right _ _
  let L : ℝ := 2 * Real.exp 1 / √w
  have hL : 0 < L := div_pos (by positivity) (Real.sqrt_pos.mpr hw)
  let δ : ℝ := min (ε/2) (ε/(8*L))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨κ,hκ,hκ1,hκ2,hr⟩ := hR δ hδ
  obtain ⟨q,hq,hg⟩ := hG κ hκ hκ1
  refine ⟨q/(2*L),by positivity,fun S _ X T hT m hm => ⟨call_nonneg X T hm,gain_summable X T m,
    fun A => ?_⟩⟩
  have T0 : 0 ≤ T := X.pos.le.trans hT
  have hd : 0 ≤ X.d := Real.sqrt_nonneg _
  set G := X.d * ∑' a : A, callGain X T m a with hGd
  have G0 : 0 ≤ G := mul_nonneg hd (tsum_nonneg fun a => call_nonneg X T hm a)
  have short (h : T ≤ ε) : q/(2*L) * (X.law.real (canMeet X T m ∩ gapIn X T m A) - ε) ≤ G := by
    refine (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ?_)).trans G0
    refine le_trans ?_ h
    exact ENNReal.toReal_le_of_le_ofReal T0
      ((measure_mono inter_subset_left).trans (meet_short X T0 hm))
  by_cases c1 : 2*κ ≤ T
  swap
  · exact short (by linarith [min_le_left (ε/2) (ε/(8*L))])
  by_cases c2 : 2*w ≤ T
  swap
  · exact short (by linarith)
  let v : Time := ⟨w,hw.le⟩
  have hp := price_set_mass X (T := T) (v := v) hw w1 (show w ≤ T/2 by linarith) hm A
  have hb := split_bound X hq hδ.le hm (hg S X T hT c1 m hm) (hr S X T hT c1 m hm) A
  have key : X.law (canMeet X T m ∩ gapIn X T m A) ≤
      ENNReal.ofReal (10*w + 2*L*(G/q + 2*δ)) := by
    refine hp.trans ?_
    change ENNReal.ofReal (10*w) + 2 * ENNReal.ofReal (L * X.d) *
      (∑' a : A, X.law (meetNear X T m a)) ≤ _
    calc _ = ENNReal.ofReal (10*w) + 2 * ENNReal.ofReal L *
          (ENNReal.ofReal X.d * ∑' a : A, X.law (meetNear X T m a)) := by
          rw [ENNReal.ofReal_mul hL.le]; ring
      _ ≤ ENNReal.ofReal (10*w) + 2 * ENNReal.ofReal L * ENNReal.ofReal (G/q + 2*δ) := by gcongr
      _ = _ := by
          rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have kr := ENNReal.toReal_le_of_le_ofReal (by positivity) key
  have d1 : 4*L*δ ≤ ε/2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (ε/2) (ε/(8*L))) (show 0 ≤ 4*L by positivity)
    refine this.trans_eq ?_
    field_simp
    norm_num
  calc _ ≤ q/(2*L) * (2*L*(G/q)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        change (X.law _).toReal - ε ≤ _
        nlinarith
    _ = G := by field_simp

end TetrominoDeposition.Mix
