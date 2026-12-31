/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GapRoom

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

lemma absorb_period (hR : 10000 ≤ R) (he : 0 ≤ e) (hc : c ≤ 10000) (hx : X+1 ≤ L) :
    c*(R^X*e) ≤ R^L*e := by
  have h₁ : 1 ≤ R := by linarith
  have h₂ := zero_lt_one.trans_le h₁
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ he
  refine (mul_le_mul_of_nonneg_right (hc.trans hR) (Real.rpow_nonneg h₂.le X)).trans ?_
  rw [mul_comm,← Real.rpow_add_one h₂.ne']
  exact Real.rpow_le_rpow_of_exponent_le h₁ hx

lemma time_small_cost (hf : RangeFrame H v a w X R A r q L D h) :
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

lemma loss_factor (ho : RangeOrder H q R A) (hh : 0 < h)
    (hE : 0 ≤ E) (hE' : E ≤ R^4*h) : (1+E/(A*h))^(H.τ+H.ε) ≤ 4 := by
  have hR := zero_lt_one.trans_le ho.period
  have hA := zero_lt_one.trans_le ho.big
  have h₁ : E/(A*h) ≤ R^4 := (div_le_iff₀ (by positivity)).mpr
    (hE'.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hh.le ho.big) (by positivity)))
  have h₂ : 1+E/(A*h) ≤ R^5 := by
    linarith only [h₁,one_le_pow₀ ho.period (n:=4),
      mul_le_mul_of_nonneg_right ho.ratio (by positivity : 0 ≤ R^4)]
  refine (Real.rpow_le_rpow (by positivity) h₂ (add_nonneg ho.valid.hτ.le ho.valid.hε.le)).trans ?_
  rw [Real.rpow_add (by positivity : 0 < R^5)]
  have he := (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ ho.period
    (by decide : (5:ℕ) ≤ 6)) ho.valid.hε.le).trans ho.width
  exact (mul_le_mul ho.edge he (by positivity) (by norm_num)).trans_eq (by norm_num)

end Chord

end TetrominoDeposition.Cell
