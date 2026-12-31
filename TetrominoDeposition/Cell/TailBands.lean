/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailTop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

lemma band_price {u : ℝ} (hq : 8 ≤ q) (hu : u ≤ 3) :
    1 ≤ Real.exp (8/q)*((1-1/q)*(1-u/q)) := by
  have hp : 0 < q := by linarith
  have h : 1-4/q ≤ (1-1/q)*(1-u/q) := by
    have hi := div_le_div_of_nonneg_right hu hp.le
    have he : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hi 1) he)
    field_simp
    nlinarith
  have hh : 1 ≤ (8/q+1)*(1-4/q) := by
    field_simp
    nlinarith
  exact hh.trans (mul_le_mul (Real.add_one_le_exp _) h
    (sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))) (Real.exp_pos _).le)

omit [IsProbabilityMeasure P] in
lemma band_level (hf : Controlled B ε) (hz : 0 < z) (hq : 8 ≤ q)
    (ht : nearTop P F B b m z q) (hi : i ∈ Icc (1:ℕ) 3) :
    sideMass P F b m ((1-(i:ℝ)/q)*z) ≤ Real.exp 8 * sideMass P F b m z := by
  have hp : 0 < q := by linarith
  have hu : (i:ℝ) ≤ 3 := by exact_mod_cast hi.2
  let y := (1-(i:ℝ)/q)*z
  have hy : 0 < y :=
    mul_pos (sub_pos.mpr ((div_lt_one hp).mpr (by linarith))) hz
  have hyz : y ≤ z := mul_le_of_le_one_left hz.le (by linarith [show 0 ≤ (i:ℝ)/q by positivity])
  have h := ht b y hy
  have hB := zero_lt_one.trans_le (hf.lower y hy)
  have hs := side_nonneg P F b m z
  have hs' := side_nonneg P F b m y
  unfold sideRatio at h
  replace h := h.trans (div_le_div_of_nonneg_left (by positivity) hB
    (hf.mono y z hy hyz))
  rw [← mul_div_assoc] at h
  replace h := (div_le_div_iff_of_pos_right hB).mp h
  have h₁ : (1-1/q)*(1-(i:ℝ)/q)*(sideMass P F b m y)^(1/q) ≤
      (sideMass P F b m z)^(1/q) := by
    apply le_of_mul_le_mul_left _ hz
    change _ * ((1-(i:ℝ)/q)*z * _) ≤ _ at h
    linarith only [h]
  have h₂ := mul_le_mul_of_nonneg_right (band_price hq hu)
    (Real.rpow_nonneg hs' (1/q))
  rw [one_mul,mul_assoc] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  have h₄ := Real.rpow_le_rpow (by positivity) h₃ hp.le
  rw [root_cancel hs' hp,Real.mul_rpow (Real.exp_pos _).le (by positivity),
    root_cancel hs hp,← Real.exp_mul,div_mul_cancel₀ _ hp.ne'] at h₄
  exact h₄

end Chord

end TetrominoDeposition.Cell
