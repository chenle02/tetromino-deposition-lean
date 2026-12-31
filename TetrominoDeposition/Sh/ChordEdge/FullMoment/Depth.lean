/-
Le Chen. P:sh-chord B5. An exponential charge for unusually deep searches. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Remote

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

open Boxes (sites)

def rate (μ : Measure Mark) := 24*Real.exp 1 / chordClock μ + 1

def charge (μ : Measure Mark) (N : Ω → Counts) (r : ℝ) (z : ℤ) (ω : Ω) :=
  Real.exp ((scoreDepth (N ω) z (initialWindow (chordTime μ r)) .output : ℝ) - rate μ * r)

lemma charge_int (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hr : 0 ≤ r) (z : ℤ) :
    Integrable (charge μ N r z) P ∧ ∫ ω, charge μ N r z ω ∂P ≤ Real.exp (-r) := by
  let w := initialWindow (chordTime μ r)
  obtain ⟨hi,hb⟩ := (full_depth hc.1 z w .output).2.2.2.2 1
  rw [show w.val.2 = chordTime μ r from rfl,Boxes.duration hμ hr,
    show w.val.1 = 0 from rfl,NNReal.coe_zero,sub_zero] at hb
  simp only [one_mul] at hi hb
  unfold charge
  simp only [Real.exp_sub,integral_div]
  refine ⟨hi.div_const _,(div_le_div_of_nonneg_right hb (Real.exp_pos _).le).trans_eq ?_⟩
  rw [← Real.exp_sub,rate]
  congr 1
  ring

def factor (v : ℝ) := (2*(4+|v|))^80 * (Nat.factorial 80 : ℝ)

lemma factor_pos (v : ℝ) : 0 ≤ factor v := by unfold factor; positivity

lemma deep {D : ℝ} (hr : 0 ≤ r) (hD : 2*A*r ≤ D) (hA : 1 ≤ A) (v : ℝ) :
    (4*D + r*|v|)^80 ≤ factor v * Real.exp (D-A*r) := by
  have hrD : r ≤ D := by nlinarith
  have hd := hr.trans hrD
  have hp := Real.pow_div_factorial_le_exp (D/2) (by positivity) 80
  have hn : (D/2)^80 ≤ ↑(Nat.factorial 80) * Real.exp (D-A*r) :=
    ((div_le_iff₀' (by positivity)).mp hp).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  calc
    _ ≤ (2*(4+|v|)*(D/2))^80 := pow_le_pow_left₀ (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right hrD (abs_nonneg v)]) _
    _ ≤ _ := by
      rw [mul_pow,factor,mul_assoc]
      exact mul_le_mul_of_nonneg_left hn (by positivity)

omit [MeasurableSpace Ω] in
/-- Even on the exceptional reach event, the 80th power at a site
costs at most a deterministic polynomial plus an exponential charge. -/
lemma high_site (hμ : 0 < chordClock μ) {ω : Ω} (hn : good (N ω)) (hd : exactDepth (N ω))
    (hr : 0 ≤ r) (v : ℝ) (z : ℤ) :
    max (chordScore μ N B r 0 z ω - r*v) 0 ^ 80 ≤
      ((8*rate μ + |v|)*r)^80 + factor v * charge μ N r z ω := by
  let D := (scoreDepth (N ω) z (initialWindow (chordTime μ r)) .output : ℝ)
  have hA : 1 ≤ rate μ := by
    unfold rate
    exact le_add_of_nonneg_left (by positivity)
  have hd' : 0 ≤ D := Nat.cast_nonneg _
  have h : chordScore μ N B r 0 z ω ≤ 4 * (1 + |(0:ℝ)|) * D := score_bound hn hd
  rw [abs_zero] at h
  have ht : max (chordScore μ N B r 0 z ω - r*v) 0 ≤ 4*D + r*|v| := by
    exact max_le (by linarith [mul_le_mul_of_nonneg_left (neg_le_abs v) hr]) (by positivity)
  refine le_trans (pow_le_pow_left₀ (le_max_right _ _) ht _) ?_
  rcases le_total D (2 * rate μ * r) with hc | hc
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (factor_pos v) (Real.exp_pos _).le)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · exact le_add_of_nonneg_of_le (by positivity) (deep hr hc hA v)

end TetrominoDeposition.Sh.ChordEdge.FullMoment
