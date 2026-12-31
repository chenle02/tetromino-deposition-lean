/-
Le Chen. The cost of a join with the tolerance C A Z, where C is the constant of
L:power-prescribed: the factor C cancels, so the saving in A is as in the library. Book,
L:power-range-tests.
-/
module

public import TetrominoDeposition.Mix.ScaleModel
public import TetrominoDeposition.Cell.WindowFrame
public import TetrominoDeposition.Cell.IntervalAdmissible
public import TetrominoDeposition.Cell.UniformBill

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Cell Cell.Chord

lemma base_square {H : ℝ} (hH : 1 ≤ H) : base H * base H ≤ periodRatio H := by
  have h1 : 1 ≤ base H := Real.one_le_rpow (by norm_num) (by linarith)
  rw [← sq, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le h1 ?_
  unfold divisions
  push_cast
  linarith

variable {H : TailParameters} {v : ℝ → ℝ} {a w X R A r q L D h C E : ℝ}

/-- The envelope at C A h, where h is the scale of the level r. -/
lemma envelope_factor (hf : RangeFrame H v a w X R A r q L D h) (hC : 1 ≤ C) (hCA : C ≤ A)
    (hA : A * A ≤ R) :
    C * (envelope H v a w L (C*A*h) / (C*A*h)) ≤ 2 / A * r⁻¹ := by
  have ho := hf.ord
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hr := zero_lt_one.trans_le hf.level
  have hA0 := zero_lt_one.trans_le ho.big
  have hC0 := zero_lt_one.trans_le hC
  have h1 : 1 ≤ C*A := one_le_mul_of_one_le_of_one_le hC ho.big
  have hg := (envelope_controlled ho.valid hf.convex hf.even hf.slope hf.duration).growth
    h (C*A) hh h1
  have h2 : (C*A)^H.ε ≤ 2 := by
    refine (Real.rpow_le_rpow (by positivity) ?_ ho.valid.hε.le).trans ho.width
    exact ((mul_le_mul_of_nonneg_right hCA hA0.le).trans hA).trans
      (le_self_pow₀ ho.period (by decide))
  have h3 := hg.trans (mul_le_mul_of_nonneg_right h2
    (envelope_nonneg ho.valid hf.slope (zero_lt_one.trans_le hf.duration) v _))
  have hu : envelope H v a w L h = h/r :=
    (eq_div_iff hr.ne').mpr ((mul_comm _ _).trans hf.equation.symm)
  rw [hu] at h3
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h3 hC0.le).trans_eq ?_
  field_simp

lemma join_bill (hf : RangeFrame H v a w X R A r q L D h) (hC : 1 ≤ C) (hCA : C ≤ A)
    (hA : A * A ≤ R) (hE : 0 ≤ E) (hE' : E ≤ R^4*h) :
    C*(C*(envelope H v a w L (C*A*h)/(C*A*h))*(1+E/(C*A*h))^(H.τ+H.ε))^q + X^(-10*q) ≤
      R^(-(12000:ℝ))*r^(-q) := by
  have ho := hf.ord
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hr := zero_lt_one.trans_le hf.level
  have hA0 := zero_lt_one.trans_le ho.big
  have hC0 := zero_lt_one.trans_le hC
  have hR := zero_lt_one.trans_le ho.period
  have he := envelope_nonneg ho.valid hf.slope (zero_lt_one.trans_le hf.duration) v (C*A*h)
  have hl : (1+E/(C*A*h))^(H.τ+H.ε) ≤ 4 := by
    refine (Real.rpow_le_rpow (by positivity) ?_
      (add_nonneg ho.valid.hτ.le ho.valid.hε.le)).trans (loss_factor ho hh hE hE')
    have : A*h ≤ C*A*h := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hC
    gcongr
  have h1 : C*(envelope H v a w L (C*A*h)/(C*A*h))*(1+E/(C*A*h))^(H.τ+H.ε) ≤
      40000000/A*r⁻¹ := by
    refine (mul_le_mul (envelope_factor hf hC hCA hA) hl (by positivity)
      (by positivity)).trans ?_
    have : 0 < A⁻¹ * r⁻¹ := by positivity
    simp only [div_eq_mul_inv]
    nlinarith
  have h2 : (C*(envelope H v a w L (C*A*h)/(C*A*h))*(1+E/(C*A*h))^(H.τ+H.ε))^q ≤
      stripBudget R r q := by
    refine (Real.rpow_le_rpow (by positivity) h1 (by linarith only [ho.moment])).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow hr.le,← Real.rpow_neg hr.le]
    exact mul_le_mul_of_nonneg_right
      (ho.saving.trans (Real.rpow_le_rpow_of_exponent_le ho.period (by norm_num))) (by positivity)
  have hb := budget_pos hR hr q
  have h3 : C + 1 ≤ R := by linarith [ho.grow]
  refine le_trans (b:=R*stripBudget R r q) ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_left h2 hC0.le, time_small_cost hf,
      mul_le_mul_of_nonneg_right h3 hb.le]
  · rw [stripBudget, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nth_rewrite 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR]
    exact Real.rpow_le_rpow_of_exponent_le ho.period (by norm_num)

end TetrominoDeposition.Mix
