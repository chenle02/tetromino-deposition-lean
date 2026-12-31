/-
Le Chen. The junction on a maximizing path. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JunctionComparison

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace Junction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {g : ℝ → ℝ} {h : TailParameters}
  {n : Counts} {b : Marks} {T d : Time} {x : ℤ} {a u ν p q R A S W w L : ℝ}

lemma test_height (ho : RangeOrder h q R A) (hv : ConvexOn ℝ univ g)
    (he : ∀ y, g (-y) = g y) (hu : |u| < a) (ht : 1 ≤ L)
    (hw : rangeSlope g a u L (heightScale h g a u L 1) R w) :
    heightScale h g a w L 1 ≤ 16*heightScale h g a u L 1 := by
  let Y := heightScale h g a u L 1
  have hb := envelope_controlled ho.valid hv he hw.1 ht
  obtain ⟨hs,hr⟩ := root_exists (envelope_controlled ho.valid hv he hu ht) (le_refl 1)
  obtain ⟨hs',hr'⟩ := root_exists hb (le_refl 1)
  have hy : 0 < Y := zero_lt_one.trans_le hs
  have h₀ : h.ε ≤ 1/2 := by linarith only [ho.valid.hδ,ho.valid.room]
  have hh : (16:ℝ)^h.ε ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16) h₀).trans ?_
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    norm_num
  have hc : envelope h g a w L Y ≤ 4*Y := by
    have ha : Y = envelope h g a u L Y := by simpa only [one_mul,Y,heightScale] using hr
    exact (compare ho hu (zero_lt_one.trans_le ht) hw).trans_eq (congrArg (4*·) ha.symm)
  refine root_test hb zero_lt_one (zero_lt_one.trans_le hs') hr'.le
    (show 0 < 16*Y by positivity) ?_
  rw [one_mul]
  exact (hb.growth Y 16 hy (by norm_num)).trans
    ((mul_le_mul hh hc (zero_le_one.trans (hb.lower _ hy)) (by norm_num)).trans_eq (by ring))

lemma whole_height (hh : h.Valid) (hv : ConvexOn ℝ univ g)
    (he : ∀ y, g (-y) = g y) (hu : |u| < a) (ht : 1 ≤ L)
    {t : ℝ} (hl : L ≤ t) (hh' : t ≤ 2*L) :
    heightScale h g a u t 1 ≤ 2*heightScale h g a u L 1 := by
  have hp := zero_lt_one.trans_le ht
  have ht' := hp.trans_le hl
  have hf := envelope_ratios hh hv he hu ht (le_refl 1) hl
  have hz := (root_exists (envelope_controlled hh hv he hu (ht.trans hl)) (le_refl 1)).1
  have hs : 0 < heightScale h g a u t 1 := zero_lt_one.trans_le hz
  have h₁ := Real.rpow_le_rpow_of_exponent_ge (div_pos hp ht') ((div_le_one ht').mpr hl)
    hh.room
  rw [Real.rpow_one] at h₁
  have hg := ((le_div_iff₀ ht').mpr (by linarith : (1:ℝ)/2*t ≤ L)).trans (h₁.trans hf.1)
  linarith only [(le_div_iff₀ hs).mp hg]

end Junction

end TetrominoDeposition.Cell
