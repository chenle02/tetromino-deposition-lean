/-
Le Chen. The final interval with a linear penalty on terminal displacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LastTail
public import TetrominoDeposition.Ages.TransferConeCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

lemma last_cone_geometric {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ => Real.exp (-t)^j) ∧
      (∑' j : ℕ, Real.exp (-t)^j) ≤ 1 + 1/t := by
  have hr : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hr' := (Real.exp_pos (-t)).le
  refine ⟨summable_geometric_of_lt_one hr' hr,?_⟩
  rw [tsum_geometric_of_lt_one hr' hr]
  have he : t ≤ Real.exp t - 1 := by linarith only [Real.add_one_le_exp t]
  refine le_trans ?_ (add_le_add le_rfl (one_div_le_one_div_of_le ht he))
  rw [one_add_div (ht.trans_le he).ne',sub_add_cancel,← inv_div,sub_div,
    div_self (Real.exp_pos _).ne',one_div,Real.exp_neg]

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

/-- The boxes at distance j widths from m incur a geometric factor for
the extra terminal penalty. Sum on both sides, including the central boxes. -/
lemma last_cone {u p l b D A B a z c w : ℝ} (ht : X.LastTail u p l b D A B)
    (_hl : 0 < l) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) (ha : 0 ≤ a)
    (hz : 0 < z) (hc : 0 < c) (hw : 0 < w) (hw' : w ≤ D/l) (m : ℝ) :
    X.law.real {ω | ∃ y : ℤ, ∃ x q, X.HasScore a p u x y ω q ∧
      z + c*|(y:ℝ)-m| < q - p*X.speed u + l/4 * |(x:ℝ)-y-b|} ≤
      2 * B * (1+2*A*D/(c*w)) * Real.exp (-(z/(2*A*D))) := by
  let t := c*w/(2*A*D)
  let K := B*Real.exp (-(z/(2*A*D)))
  have hK : 0 ≤ K := mul_nonneg hB.le (Real.exp_pos _).le
  obtain ⟨hs,hs'⟩ := last_cone_geometric (by unfold t; positivity : 0 < t)
  let E (y : ℤ) (ω : Ω) := ∃ x q, X.HasScore a p u x y ω q ∧
    z + c*|(y:ℝ)-m| < q - p*X.speed u + l/4 * |(x:ℝ)-y-b|
  refine (transfer_cone_cover hw m E (hs.mul_left K) ?_).trans ?_
  · intro j F hF hj
    let n := (z + c*(j*w))/(A*D)
    have hn : 0 ≤ n := by unfold n; positivity
    have hF' := fun i hi k hk => (hF i hi k hk).trans hw'
    refine (measureReal_mono ?_).trans ((ht a ha n hn F hF').trans_eq ?_)
    · rintro ω ⟨y,hy,x,q,hq,hzq⟩
      refine ⟨y,hy,x,q,hq,lt_of_le_of_lt ?_ hzq⟩
      unfold n
      rw [div_mul_cancel₀ _ (mul_pos hA hD).ne']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hj y hy) hc.le)
    · unfold K t n
      rw [← Real.exp_natCast_mul,mul_assoc,← Real.exp_add]
      congr 2
      ring
  · rw [hs.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' hK)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    unfold K t
    rw [one_div,inv_div]
    ring

end TetrominoDeposition.Ages.Diagram
