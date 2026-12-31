/-
Le Chen. The midpoint comparison and range after a block. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.SpreadTarget
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

lemma low_le (h : Surface L) (x : ZMod L) : low h ≤ h x :=
  Finset.inf'_le h (Finset.mem_univ x)

lemma halfRange_nonneg (h : Surface L) : 0 ≤ halfRange h :=
  div_nonneg (sub_nonneg.mpr ((low_le h 0).trans (le_peak h 0))) (by norm_num)

lemma mean_square_about (h : Surface L) (c : ℝ) :
    mean (fun x => (h x - c)^2) = widthSq h + (mean h - c)^2 := by
  have hl : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [widthSq_eq]
  unfold mean
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  field_simp
  ring

lemma width_le_halfRange (h : Surface L) : widthSq h ≤ halfRange h ^ 2 := by
  let c := (peak h + low h) / 2
  have hx (x) : (h x - c)^2 ≤ halfRange h ^ 2 := by
    refine sq_le_sq.mpr ((abs_le.mpr ?_).trans (le_abs_self (halfRange h)))
    unfold c halfRange
    constructor <;> linarith [le_peak h x, low_le h x]
  refine (le_add_of_nonneg_right (sq_nonneg (mean h - c))).trans ?_
  rw [← mean_square_about]
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  rw [mean,div_le_iff₀ hl]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hx x)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_comm]

lemma halfRange_step {w : List (Letter L)} (hw : Fits w) (h : Surface L) :
    halfRange (run w h) ≤ peak (run w 0) / 2 + halfRange h := by
  have hb : low h ≤ low (run w h) :=
    Finset.le_inf' _ _ fun x _ => (low_le h x).trans (run_grows hw h x)
  unfold halfRange
  linarith [peak_upper hw h]

lemma halfRange_success {w : List (Letter L)} (hw : Fits w) (h : Surface L)
    (hb : peak h ≤ low (run w h)) : halfRange (run w h) ≤ peak (run w 0) / 2 := by
  unfold halfRange
  linarith [peak_upper hw h]

end TetrominoDeposition.Ring
