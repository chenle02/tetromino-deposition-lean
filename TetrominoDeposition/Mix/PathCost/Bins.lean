/-
Le Chen. L:mix-a33: bins of width W, and the moment of the largest
violation on one piece with half of the price of the displacement. The sum over the next bin
is a constant.
-/
module

public import TetrominoDeposition.Mix.PathCost.Chain
public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Cell.PhysicalModulusMoment
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.PathCost

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Cell.PhysicalModulus (expMomentBound tail_exp_moment)

/-! ### Bins -/

/-- The bin of the site y, and the first and last sites of the bin k. -/
def binOf (W : ℝ) (y : ℤ) : ℤ := ⌊(y:ℝ) / W⌋
def binLo (W : ℝ) (k : ℤ) : ℤ := ⌈(k:ℝ) * W⌉
def binHi (W : ℝ) (k : ℤ) : ℤ := ⌊((k:ℝ) + 1) * W⌋

variable {W : ℝ}

lemma bin_le (hW : 1 ≤ W) (k : ℤ) : binLo W k ≤ binHi W k := by
  refine Int.le_floor.2 ?_
  have h := (Int.ceil_lt_add_one ((k:ℝ) * W)).le
  unfold binLo
  linarith

lemma bin_width (k : ℤ) : (binHi W k : ℝ) - binLo W k ≤ W := by
  have h1 := Int.floor_le (((k:ℝ) + 1) * W)
  have h2 := Int.le_ceil ((k:ℝ) * W)
  unfold binHi binLo
  linarith

lemma mem_bin (hW : 0 < W) (y : ℤ) : y ∈ Icc (binLo W (binOf W y)) (binHi W (binOf W y)) := by
  have h1 := (le_div_iff₀ hW).1 (Int.floor_le ((y:ℝ) / W))
  have h2 := (div_lt_iff₀ hW).1 (Int.lt_floor_add_one ((y:ℝ) / W))
  exact ⟨Int.ceil_le.2 h1, Int.le_floor.2 h2.le⟩

lemma bin_dist (hW : 0 < W) (x y : ℤ) :
    |((binOf W y - binOf W x : ℤ) : ℝ)| - 1 ≤ |(x:ℝ) - y| / W := by
  have h1 := Int.floor_le ((y:ℝ) / W)
  have h2 := (Int.lt_floor_add_one ((y:ℝ) / W)).le
  have h3 := Int.floor_le ((x:ℝ) / W)
  have h4 := (Int.lt_floor_add_one ((x:ℝ) / W)).le
  have h5 : |(x:ℝ) - y| / W = |(x:ℝ) / W - y / W| := by
    rw [← sub_div, abs_div, abs_of_pos hW]
  rw [h5, Int.cast_sub, binOf, binOf]
  have h6 := le_abs_self ((x:ℝ) / W - y / W)
  have h7 := neg_abs_le ((x:ℝ) / W - y / W)
  rw [sub_le_iff_le_add, abs_le]
  constructor <;> linarith

/-- An interval of length W meets at most the bins of its left end and the next one. -/
lemma bin_near (hW : 0 < W) {c : ℝ} {y : ℤ} (h : c ≤ y) (h' : (y:ℝ) ≤ c + W) :
    binOf W y = ⌊c / W⌋ ∨ binOf W y = ⌊c / W⌋ + 1 := by
  have h1 : ⌊c / W⌋ ≤ binOf W y := Int.floor_mono (div_le_div_of_nonneg_right h hW.le)
  have h2 : binOf W y ≤ ⌊c / W + 1⌋ := Int.floor_mono (by
    rw [← div_self hW.ne', ← add_div]
    exact div_le_div_of_nonneg_right h' hW.le)
  rw [Int.floor_add_one] at h2
  omega

/-! ### The price of the next bin -/

/-- The price of a change of k bins. -/
def binPrice (η : ℝ) (k : ℤ) : ℝ := Real.exp (-(η * (|(k:ℝ)| - 1)))

lemma binPrice_nonneg (η : ℝ) (k : ℤ) : 0 ≤ binPrice η k := (Real.exp_pos _).le

lemma binPrice_summable {η : ℝ} (hη : 0 < η) : Summable (binPrice η) := by
  have h0 : Summable fun n : ℕ => Real.exp η * Real.exp (n * -η) :=
    (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hη)).mul_left _
  have h1 (n : ℕ) : Real.exp η * Real.exp (n * -η) = binPrice η n := by
    rw [binPrice, ← Real.exp_add, Int.cast_natCast, Nat.abs_cast]
    congr 1
    ring
  have h2 (n : ℕ) : binPrice η (-(n:ℤ)) = binPrice η n := by
    simp only [binPrice, Int.cast_neg, abs_neg]
  simp only [h1] at h0
  exact Summable.of_nat_of_neg h0 (by simpa only [h2] using h0)

def binSum (η : ℝ) : ℝ := ∑' k, binPrice η k

lemma binSum_nonneg (η : ℝ) : 0 ≤ binSum η := tsum_nonneg (binPrice_nonneg η)

lemma binPrice_tsum {η : ℝ} (hη : 0 < η) (a : ℤ) :
    ∑' b, ENNReal.ofReal (binPrice η (a - b)) = ENNReal.ofReal (binSum η) := by
  rw [binSum, ENNReal.ofReal_tsum_of_nonneg (binPrice_nonneg η) (binPrice_summable hη)]
  exact (Equiv.subLeft a).tsum_eq (fun k => ENNReal.ofReal (binPrice η k))

/-! ### One piece -/

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- The tail of E:mix-10 for one diagram, at the full age r with the scale A. -/
def PieceTail (X : Diagram S) (r A c C : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → ∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ 2 * A ^ 2 →
    X.law.real (X.excess 0 r (1 / A) A 0 r z i j) ≤ C * Real.exp (-(c * z))

/-- The weight of a piece from the bin a to the bin b. -/
def pieceWeight (X : Diagram S) (r A θ : ℝ) (hA : 1 ≤ A ^ 2) (a b : ℤ) (R : Counts × Marks) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ * worst X r A (bin_le hA a) R)) *
    ENNReal.ofReal (binPrice (θ/4) (a - b))

lemma pieceWeight_meas (r A θ : ℝ) (hA : 1 ≤ A ^ 2) (a b : ℤ) :
    Measurable (pieceWeight X r A θ hA a b) :=
  (((worst_meas X r A _).const_mul θ).exp.ennreal_ofReal).mul_const _

lemma pieceWeight_mean {r A c C : ℝ} (hr : 0 ≤ r) (hA₀ : 0 < A) (hA : 1 ≤ A ^ 2) (hc : 0 < c)
    (hC : 0 < C) (h : PieceTail X r A c C) {e : ℝ} (he : 0 ≤ e) (a b : ℤ) :
    ∫⁻ ω, pieceWeight X r A (c/2) hA a b (pieceRecord X e r ω) ∂X.law ≤
      ENNReal.ofReal (expMomentBound C c (c/2)) * ENNReal.ofReal (binPrice (c/2/4) (a - b)) := by
  have hm : Measurable fun ω => worst X r A (bin_le hA a) (pieceRecord X e r ω) :=
    (worst_meas X r A _).comp (pieceRecord_meas e r)
  simp only [pieceWeight]
  rw [lintegral_mul_const _ (hm.const_mul _).exp.ennreal_ofReal]
  refine mul_le_mul_left (tail_exp_moment hm hC hc (half_pos hc) (half_lt_self hc)
    fun z hz => ?_) _
  refine (worst_tail he hr hA₀ (bin_le hA a) z).trans (h z (by linarith) _ _ (bin_le hA a) ?_)
  linarith [bin_width (W := A ^ 2) a]

/-- The gain of a piece and half of the price of its displacement, by the weight of its bins. -/
lemma piece_le_weight {ω : S} (hn : good (X.N ω)) {e r A θ : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hA₀ : 0 < A) (hA : 1 ≤ A ^ 2) (hθ : 0 ≤ θ) {cs : List ℤ} {x y q : ℤ}
    (hq : runs X ω e (e+r) cs x y q) :
    ENNReal.ofReal (Real.exp (θ * (gain X r q / A + |(x:ℝ) - y| / (4 * A ^ 2)))) ≤
      pieceWeight X r A θ hA (binOf (A ^ 2) y) (binOf (A ^ 2) x) (pieceRecord X e r ω) := by
  have hW : 0 < A ^ 2 := by positivity
  have h1 := gain_le_worst hn he hr hA₀ (bin_le hA (binOf (A ^ 2) y)) (mem_bin hW y) hq
  have h2 := bin_dist hW x y
  rw [pieceWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, binPrice, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h3 : gain X r q / A + |(x:ℝ) - y| / (4 * A ^ 2) + |(x:ℝ) - y| / A ^ 2 / 4 ≤
      worst X r A (bin_le hA (binOf (A ^ 2) y)) (pieceRecord X e r ω) := by
    have h4 := (div_le_iff₀ hA₀).2 h1
    have h5 : (gain X r q + |(x:ℝ) - y| / (2*A)) / A =
        gain X r q / A + |(x:ℝ) - y| / (4 * A ^ 2) + |(x:ℝ) - y| / A ^ 2 / 4 := by
      field_simp
      ring
    rwa [h5] at h4
  have h6 := mul_le_mul_of_nonneg_left h3 hθ
  have h7 := mul_le_mul_of_nonneg_left h2 (div_nonneg hθ zero_le_four)
  linarith

end TetrominoDeposition.Mix.PathCost
