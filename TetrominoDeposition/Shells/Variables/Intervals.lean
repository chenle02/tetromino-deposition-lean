/-
Le Chen. The dyadic slabs on one half-axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Allowance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Graphical (Time)

lemma radius_one (j : ℕ) : 1 ≤ radius j := one_le_pow₀ (by norm_num)

lemma radius_mono : Monotone radius :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num) h

lemma span_one (I : Band) : 1 ≤ span I := radius_one _

lemma span_pos (I : Band) : 0 < span I := radius_pos _

lemma inner_nonneg (I : Band) : 0 ≤ inner I := by
  unfold inner
  split
  · exact le_rfl
  · exact (span_pos I).le

lemma outer_eq (I : Band) : outer I = radius I.2 := by
  rcases I with ⟨b, _|n⟩
  · simp [outer, inner, span, level]
  · simp [outer, inner, span, level, radius, pow_succ, mul_two]

lemma face_order (I : Band) : right I - left I = span I := by
  unfold right left outer
  split <;> ring

lemma left_lt_right (I : Band) : left I < right I :=
  sub_pos.mp ((face_order I).symm ▸ span_pos I : 0 < right I - left I)

lemma radius_le_inner {i j : ℕ} (h : i < j) (b : Bool) : radius i ≤ inner (b,j) := by
  have hj : j ≠ 0 := Nat.ne_zero_of_lt h
  simp only [inner, ite_eq_right hj, span, level]
  apply radius_mono
  omega

lemma outer_nn (I : Band) :
    (outer I).toNNReal = (inner I).toNNReal + (span I).toNNReal :=
  Real.toNNReal_add (inner_nonneg I) (span_pos I).le

def interval (I : Band) : Set Time := Ioc (inner I).toNNReal (outer I).toNNReal

lemma intervals_disjoint (b : Bool) : Pairwise fun i j : ℕ =>
    Disjoint (interval (b,i)) (interval (b,j)) := by
  have h : ∀ {i j : ℕ}, i < j → Disjoint (interval (b,i)) (interval (b,j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy.1.not_ge (hx.2.trans (Real.toNNReal_mono ((outer_eq _).le.trans (radius_le_inner hij b))))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact h h'
  · exact (h h').symm

end TetrominoDeposition.Shells.Variables
