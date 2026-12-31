/-
Le Chen. P:sh-chord A3, Chapter 20. The A2 prescribed-site test fits the mark range window.
Its cost remains uniform for every allowed displacement up to loss R^4 h. Adapted from
Cell/IntervalSavings, UniformBill and IntervalAdmissible.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Window
public import TetrominoDeposition.Cell.IntervalAdmissible

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell Cell.Chord

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

lemma time_small_cost_convex (hf : MarkRanges.WindowData H v a w X R A r q L D h) :
    X^(-10*q) ≤ stripBudget R r q := by
  have ht := zero_lt_one.trans_le hf.time
  have hr := zero_lt_one.trans_le hf.level
  have hR := zero_lt_one.trans_le hf.ord.period
  have h₁ : X^(-(1:ℝ)) ≤ R^(-(12020:ℝ)) := by
    rw [Real.rpow_neg ht.le,Real.rpow_neg hR.le,Real.rpow_one]
    exact inv_anti₀ (by positivity) hf.period
  have h₂ : X^(-q) ≤ r^(-q) :=
    Real.rpow_le_rpow_of_nonpos hr hf.levelHi (by linarith only [hf.ord.moment])
  refine le_trans ?_ (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  rw [← Real.rpow_add ht]
  exact Real.rpow_le_rpow_of_exponent_le hf.time (by linarith only [hf.ord.moment])

lemma scaled_envelope_convex (hf : MarkRanges.WindowData H v a w X R A r q L D h) :
    envelope H v a w L (A*h)/(A*h) ≤ 2/A*r⁻¹ := by
  have ho := hf.ord
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hr := zero_lt_one.trans_le hf.level
  have hA := zero_lt_one.trans_le ho.big
  have hg := (Slope.envelope_controlled ho.valid hf.convex hf.slope hf.duration).growth
    h A hh ho.big
  have h₆ : A^H.ε ≤ 2 := by
    refine (Real.rpow_le_rpow hA.le ?_ ho.valid.hε.le).trans ho.width
    exact ho.base_le.trans (by simpa only [pow_one] using
      (pow_le_pow_right₀ ho.period (by decide : (1:ℕ) ≤ 6)))
  have h₇ := hg.trans (mul_le_mul_of_nonneg_right h₆
    (envelope_nonneg ho.valid hf.slope (zero_lt_one.trans_le hf.duration) v _))
  have hu : envelope H v a w L h = h/r :=
    (eq_div_iff hr.ne').mpr ((mul_comm _ _).trans hf.equation.symm)
  rw [hu] at h₇
  rw [div_le_iff₀ (by positivity)]
  exact h₇.trans_eq (by field_simp)

lemma uniform_bill_convex (hf : MarkRanges.WindowData H v a w X R A r q L D h)
    (hE : 0 ≤ E) (hE' : E ≤ R^4*h) :
    4000*(pieceBound H v a w L (A*h) E)^q+X^(-10*q) ≤ R^(-(12000:ℝ))*r^(-q) := by
  have ho := hf.ord
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hr := zero_lt_one.trans_le hf.level
  have hA := zero_lt_one.trans_le ho.big
  have he := envelope_nonneg ho.valid hf.slope (zero_lt_one.trans_le hf.duration) v (A*h)
  have h₀ : 0 ≤ pieceBound H v a w L (A*h) E := by unfold pieceBound; positivity
  have h₁ : pieceBound H v a w L (A*h) E ≤ 40000000/A*r⁻¹ := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (scaled_envelope_convex hf) (by norm_num : (0:ℝ) ≤ 513000))
      (loss_factor ho hh hE hE') (by positivity) (by positivity)).trans ?_
    field_simp
    norm_num
  have h₂ : (pieceBound H v a w L (A*h) E)^q ≤ stripBudget R r q := by
    refine (Real.rpow_le_rpow h₀ h₁ (by linarith only [ho.moment])).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow hr.le,← Real.rpow_neg hr.le]
    exact mul_le_mul_of_nonneg_right
      (ho.saving.trans (Real.rpow_le_rpow_of_exponent_le ho.period (by norm_num))) (by positivity)
  refine le_trans (b:=4001*stripBudget R r q) (by linarith only [h₂,time_small_cost_convex hf]) ?_
  exact absorb_period ho.ratio (by positivity) (by norm_num) (by norm_num)

lemma link_conditions_convex (hf : MarkRanges.WindowData H v a w X R A r q L D h)
    (hL : X/R ≤ L) (he : E ≤ R^4*h) :
    X^(-(3:ℝ)/1000) ≤ edgeDist a w ∧
    X^((89:ℝ)/100) ≤ L ∧ L ≤ 3*X ∧ X^((44:ℝ)/100) ≤ A*h ∧
    A*h ≤ X^((51:ℝ)/100) ∧ E ≤ X^((51:ℝ)/100) ∧ E ≤ X^((5:ℝ)/1000)*(A*h) := by
  have ht := hf.time
  have hh := (tp_pos ht _).trans_le hf.height
  have ho := hf.ord
  obtain ⟨h₁,h₂⟩ := clock_powers ht ho.period hf.tiny hL
  have h₃ : R^4*h ≤ X^((51:ℝ)/100) := by
    refine (mul_le_mul h₂ hf.heightHi hh.le (tp_pos ht _).le).trans ?_
    rw [tp_mul ht,tp]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h₄ := le_mul_of_one_le_left hh.le ho.big
  have h₅ : A ≤ R^4 := ho.base_le.trans (by simpa only [pow_one] using pow_le_pow_right₀ ho.period (by decide : (1:ℕ) ≤ 4))
  refine ⟨(Real.rpow_le_rpow_of_exponent_le ht (by norm_num : -(3:ℝ)/1000 ≤ -1/2000)).trans
    hf.margin,?_,by linarith only [hf.length,ht],?_,
    (mul_le_mul_of_nonneg_right h₅ hh.le).trans h₃,he.trans h₃,
    he.trans (mul_le_mul h₂ h₄ hh.le (tp_pos ht 5).le)⟩
  · rwa [tp,show (890:ℝ)/1000 = 89/100 by norm_num] at h₁
  refine le_trans ?_ (hf.height.trans h₄)
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

end TetrominoDeposition.Sh.Link.MarkReplace
