/-
Le Chen. Common tail parameters in the original allowance units. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LowIter
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u r H l ξ N A : ℝ}

lemma quarter_floor (t : ℝ) : (1/4:ℝ)^⌊t⌋₊ ≤ Real.exp 6 * Real.exp (-t) := by
  have he : (1/4:ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith only [Real.exp_one_lt_three])
  refine (pow_le_pow_left₀ (by norm_num) he ⌊t⌋₊).trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [Nat.lt_floor_add_one t]

lemma tail_units (h : LineInput.{v}) (hk : X.KernelInput) (hH : 0 < H)
    (hl : 0 < l) (hA : 1 ≤ A) (hN : 1 ≤ N)
    (hu : X.BoxTail u r l ξ (N*H)) (hd : X.LowBound u r (A*(N*H))) :
    X.Tails (2*A*N)⁻¹ (Real.exp 6) u r l H ξ := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hD : 0 < 2*A*N := by positivity
  intro e he z hz
  let t := (2*A*N)⁻¹*z
  have ht : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hD.le) (zero_le_one.trans hz)
  have heq : t*(2*A*N) = z := by
    unfold t
    rw [mul_comm _ z,mul_assoc,inv_mul_cancel₀ hD.ne',mul_one]
  have hle : t*N ≤ z := by
    have h' := mul_le_mul_of_nonneg_right (show 1 ≤ 2*A by linarith) (mul_nonneg ht hn.le)
    linarith only [heq,h']
  rw [neg_mul]
  constructor
  · intro i j _ hij
    have hF : ∀ x ∈ Finset.Icc i j, ∀ y ∈ Finset.Icc i j, (x:ℝ)-y ≤ N*H/l := by
      intro x hx y hy
      refine (sub_le_sub (Int.cast_le.mpr (Finset.mem_Icc.mp hx).2)
        (Int.cast_le.mpr (Finset.mem_Icc.mp hy).1)).trans (hij.trans ?_)
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hH.le hN) hl.le
    by_cases hr : 0 ≤ r
    · refine (measureReal_mono ?_).trans (hu e r ⟨hr,le_rfl⟩ he t _ hF)
      rintro ω ⟨p,hp,y,hy,x,q,hq,hq'⟩
      refine ⟨p,hp,y,Finset.mem_Icc.mpr hy,x,q,hq,lt_of_le_of_lt ?_ hq'⟩
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hH.le
    have hnil : X.excess u r l H ξ e z i j = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨_,hp,_⟩ => hr (hp.1.trans hp.2)
    rw [hnil,measureReal_empty]
    positivity
  intro p hp
  have h' := low_iter h hk hd (by positivity) ⌊t⌋₊ e p hp (hp.2.trans he) 0
  refine (measureReal_mono ?_).trans (h'.trans (quarter_floor t))
  have hh := mul_le_mul_of_nonneg_right (Nat.floor_le ht) hD.le
  rw [heq] at hh
  intro ω hω
  change z*H < p*X.speed u - X.score (e-p) p u 0 ω at hω
  change X.score (e-p) p u 0 ω - p*X.speed u < -((⌊t⌋₊:ℝ)*(2*(A*(N*H))))
  linarith only [hω,mul_le_mul_of_nonneg_right hh hH.le]

end Diagram

end TetrominoDeposition.Ages
