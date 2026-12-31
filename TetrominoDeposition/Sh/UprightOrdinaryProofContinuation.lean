/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. Continuation, slope
bounds and the origin.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryProofTangent

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Graphical Shells Shells.Variables

open Dual

variable {S : Scales} {g : ℝ → ℝ} {p q l w : ℝ}

lemma at_one (h : Standing S g) (hc : cone g q l) (x : ℝ) :
    continued g q l x = Phi g l 1 x := by
  unfold continued
  split_ifs with hx
  · exact (h.phi_eq_Phi hc.2.1.le (maximizes h hc) hx).2
  · rw [h.Phi_outside hc.2.1.le (maximizes h hc) (not_le.mp hx).le, support_eq h hc.2.2]
    ring

lemma shape_eq (h : Standing S g) (hc : cone g q l) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    shape g q l t x = Phi g l t x := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    rw [shape, ite_eq_left rfl, h.Phi_at_zero hc.2.1.le]
  · rw [shape, ite_eq_right ht.ne', h.Phi_scale hc.2.1.le ht, at_one h hc]

lemma has_support (h : Standing S g) (hc : cone g q l) (hw : |w| ≤ q) :
    ∃ p, supports g w p := by
  obtain ⟨hb, he⟩ := h.phi_eq_Phi hc.2.1.le (maximizes h hc) hw
  obtain ⟨p, -, hp⟩ := h.Phi_attained hc.2.1.le 1 w
  exact ⟨p, supported_of_eq hb (by rw [he,hp,one_mul])⟩

lemma slopes_mono {z r : ℝ} (hp : supports g w p) (hr : supports g z r) (hw : w < z) :
    p ≤ r := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hw)
  linarith [hp.2 z hr.1, hr.2 w hp.1]

lemma slope_mem (h : Standing S g) (hc : cone g q l) (hw : |w| < q)
    (hp : supports g w p) : p ∈ Icc (-l) l := by
  obtain ⟨hb, he⟩ := h.phi_eq_Phi hc.2.1.le (maximizes h hc)
    (show |-q| ≤ q by rw [abs_neg, abs_of_pos hc.1])
  have hn : supports g (-q) (-l) := by
    apply supported_of_eq hb
    rw [he, ← h.Phi_abs hc.2.1.le 1 (-q), abs_neg, abs_of_pos hc.1,
      ← (h.phi_eq_Phi hc.2.1.le (maximizes h hc) (abs_of_pos hc.1).le).2,
      support_eq h hc.2.2, h.kappa_neg, neg_mul_neg]
  exact ⟨slopes_mono hn hp (abs_lt.mp hw).1, slopes_mono hp hc.2.2 (abs_lt.mp hw).2⟩

/-- The physical identity gives strict positivity of κ off the origin:
evaluate it on a reciprocal scale smaller than the proposed slope. -/
lemma horizontal (h : Standing S g) (hp : supports g 0 p) : p = 0 := by
  by_contra hp0
  have ha := abs_pos.mpr hp0
  obtain ⟨t, ht, ht0⟩ := (((tendsto_of_physical h.physical).eventually_ge_atTop (1/|p|)).and
    (eventually_gt_atTop 0)).exists
  have hb := h.B_pos ht0
  have hi : |1 / S.B t| ≤ |p| := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / S.B t), div_le_iff₀ hb, mul_comm]
    exact (div_le_iff₀ ha).mp ht
  have hk := h.kappa_abs_le hi
  rw [h.kappa_inv ht0] at hk
  have hk0 := (div_pos hb ht0).trans_le hk
  linarith [phi_nonneg hp.1, support_eq h hp]

end TetrominoDeposition.Sh.Upright.Ordinary
