/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.IntervalSavings

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma scaled_envelope (hf : RangeFrame H v a w X R A r q L D h) :
    envelope H v a w L (A*h)/(A*h) ≤ 2/A*r⁻¹ := by
  have ho := hf.ord
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hr := zero_lt_one.trans_le hf.level
  have hA := zero_lt_one.trans_le ho.big
  have hg := (envelope_controlled ho.valid hf.convex hf.even hf.slope hf.duration).growth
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

lemma uniform_bill (hf : RangeFrame H v a w X R A r q L D h)
    (hE : 0 ≤ E) (hE' : E ≤ R^4*h) :
    4000*(pieceBound H v a w L (A*h) E)^q+X^(-10*q) ≤ R^(-(12000:ℝ))*r^(-q) := by
  have ho := hf.ord
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hr := zero_lt_one.trans_le hf.level
  have hA := zero_lt_one.trans_le ho.big
  have he := envelope_nonneg ho.valid hf.slope (zero_lt_one.trans_le hf.duration) v (A*h)
  have h₀ : 0 ≤ pieceBound H v a w L (A*h) E := by unfold pieceBound; positivity
  have h₁ : pieceBound H v a w L (A*h) E ≤ 40000000/A*r⁻¹ := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (scaled_envelope hf) (by norm_num : (0:ℝ) ≤ 513000))
      (loss_factor ho hh hE hE') (by positivity) (by positivity)).trans ?_
    field_simp
    norm_num
  have h₂ : (pieceBound H v a w L (A*h) E)^q ≤ stripBudget R r q := by
    refine (Real.rpow_le_rpow h₀ h₁ (by linarith only [ho.moment])).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow hr.le,← Real.rpow_neg hr.le]
    exact mul_le_mul_of_nonneg_right
      (ho.saving.trans (Real.rpow_le_rpow_of_exponent_le ho.period (by norm_num))) (by positivity)
  refine le_trans (b:=4001*stripBudget R r q) (by linarith only [h₂,time_small_cost hf]) ?_
  exact absorb_period ho.ratio (by positivity) (by norm_num) (by norm_num)

end Chord

end TetrominoDeposition.Cell
