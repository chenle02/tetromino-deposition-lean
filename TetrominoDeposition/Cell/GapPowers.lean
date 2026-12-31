/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeApplication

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

lemma double_scale (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hH : H.Valid) (hb : |w| < a) (hr : 1 ≤ r) (hs : 1 ≤ X) :
    heightScale H v a w (X+X) r ≤ 2*heightScale H v a w X r := by
  have hp := zero_lt_one.trans_le hs
  have hl : X ≤ X+X := by linarith
  have he := (envelope_ratios hH hv hf hb hs hr hl).1
  have hg := Real.rpow_le_rpow_of_exponent_ge (div_pos hp (hp.trans_le hl))
    ((div_le_one (hp.trans_le hl)).mpr hl) hH.room
  rw [Real.rpow_one] at hg
  have hx := zero_lt_one.trans_le (scale_solution hH hv hf hb (hs.trans hl) hr).1
  have ht : (1:ℝ)/2 ≤ X/(X+X) := (div_le_div_iff₀ (by norm_num) (hp.trans_le hl)).mpr
    (by linarith)
  linarith only [(le_div_iff₀ hx).mp (ht.trans (hg.trans he))]

lemma gap_shrink (hA : 2 ≤ A) (hx : 1 ≤ X) (hd : L = X*A^800) (hδ : H.δ ≤ 1/10000) :
    (X/L)^((1:ℝ)/2-H.δ) ≤ (A^320)⁻¹ := by
  have ha : 1 ≤ A := by linarith
  have hp := zero_lt_one.trans_le ha
  have hh := zero_lt_one.trans_le hx
  rw [hd,show X/(X*A^800) = (A^800)⁻¹ by field_simp]
  refine (Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < (A^800)⁻¹)
    (inv_le_one_of_one_le₀ (one_le_pow₀ ha)) (by linarith : (2:ℝ)/5 ≤ 1/2-H.δ)).trans_eq ?_
  rw [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul hp.le,
    show (↑(800:ℕ):ℝ)*(2/5) = ↑(320:ℕ) by norm_num,Real.rpow_natCast]

lemma gap_expansion (hA : 2 ≤ A) (hD : 1 ≤ D) (hZ : 0 < Z)
    (he : D/Z ≤ (A^320)⁻¹) : 4*(A^300*(⌈D⌉₊:ℝ)+1) ≤ Z := by
  have ha : 1 ≤ A := by linarith
  have hp := zero_lt_one.trans_le ha
  have h₁ : A^320*D ≤ Z := by
    rw [← one_div] at he
    linarith only [(div_le_div_iff₀ hZ (by positivity)).mp he]
  have h₂ : 16*A^300 ≤ A^320 := by
    rw [show (320:ℕ) = 20+300 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num : (16:ℝ) ≤ 2^20)
      (pow_le_pow_left₀ (by norm_num) hA 20)) (by positivity)
  have hd : (⌈D⌉₊:ℝ) ≤ 2*D := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hD)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans hD),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ A^300),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha (n:=300)) hD]

end Chord

end TetrominoDeposition.Cell
