/-
Le Chen. P:sh-chord A3, Chapter 20. Both ends enter the upper bound for the displacement
width. Adapted from Cell/NumericalWidth and RangeRatios.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Height

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {v : ℝ → ℝ} {a w s t r T R : ℝ} {P : TailParameters}
variable {H : TailParameters} {b X L C : ℝ}

lemma numerical_width_of_convex (hP : P.Valid) (hd : P.δ ≤ 1/10000) (hv : ConvexOn ℝ univ v)
    (ht : 1 ≤ T) (hu : Relevant P v a w T r)
    (hR : 2 ≤ R) (hb : R ≤ T^((1:ℝ)/2000)) (hs : s ∈ Icc (T/R) (2*T))
    (hw : T^(-(1:ℝ)/2000) ≤ edgeDist a w) :
    let S := heightScale P v a w s r
    let W := widthScale P v a w s r
    S/a ≤ W ∧ W ≤ (2*|leftRate v a + mirrorRate v a|+2)*T := by
  intro S W
  have hp := zero_lt_one.trans_le ht
  have ht' := window_time ht hR hb hs
  have hq := zero_lt_one.trans_le ht'
  have h₁ : 0 < S := zero_lt_one.trans_le (Slope.scale_solution hP hv hu.1 ht' hu.2.2.1).1
  have h₂ := (numerical_height_of_convex hP hd hv ht hu hR hb hs).2
  have h₃ : S/edgeDist a w ≤ T := by
    rw [div_le_iff₀ (edge_pos hu.1)]
    refine h₂.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hw hp.le))
    simpa only [Real.rpow_add hp,Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le ht
        (show (502:ℝ)/1000 ≤ 1 + -(1:ℝ)/2000 by norm_num))
  have h₄ := mul_le_mul (le_abs_self (leftRate v a + mirrorRate v a)) hs.2 hq.le
    (abs_nonneg _)
  refine ⟨Slope.width_lower hv hu.1 hq h₁,(Slope.width_upper hv hu.1 hq h₁).trans ?_⟩
  rw [mul_div_assoc]
  linarith only [h₃,h₄]

lemma width_step_of_convex (hv : ConvexOn ℝ univ v)
    (hH : H.Valid) (hb : |b| < a) (hr : 1 ≤ r)
    (hs : 1 ≤ X) (hl : X ≤ L) (hC : L ≤ C*X) :
    let W := widthScale H v a b
    W X r ≤ W L r ∧ W L r ≤ C*W X r := by
  intro W
  have hp := zero_lt_one.trans_le hs
  have hl' := hp.trans_le hl
  obtain ⟨_,h₁,h₂,h₃⟩ := Slope.envelope_ratios hH hv hb hs hr hl
  have h₄ := Real.rpow_le_one (div_pos hp hl').le ((div_le_one hl').mpr hl)
    (by linarith only [hH.room,hH.hε] : 0 ≤ (1:ℝ)/2-H.δ)
  have hw : 0 < W L r := Slope.scale_width_pos hH hv hb (hs.trans hl) hr
  refine ⟨(div_le_one hw).mp (h₃.trans (h₁.trans h₄)),?_⟩
  have hc : 0 < C := pos_of_mul_pos_left (hl'.trans_le hC) hp.le
  have h₅ : 1/C ≤ X/L := (div_le_div_iff₀ hc hl').mpr (by linarith only [hC])
  have h₆ := (div_le_div_iff₀ hc hw).mp (h₅.trans h₂)
  linarith only [h₆]

lemma range_ratios_of_convex (hv : ConvexOn ℝ univ v)
    (hH : H.Valid) (hb : |b| < a) (hr : 1 ≤ r)
    (ht : 1 ≤ T) (hR : 1 ≤ R) (hs : 1 ≤ L) (hl : L ∈ Icc (T/R) (2*T)) :
    let W := widthScale H v a b
    W L r ≤ 2*W T r ∧ W T r ≤ R*W L r := by
  intro W
  have hp := zero_lt_one.trans_le hR
  have hw : 0 < W T r := Slope.scale_width_pos hH hv hb ht hr
  rcases le_total L T with h|h
  · obtain ⟨hi,hj⟩ := width_step_of_convex hv hH hb hr hs h
      (show T ≤ R*L by rw [mul_comm]; exact (div_le_iff₀ hp).mp hl.1)
    exact ⟨hi.trans (le_mul_of_one_le_left hw.le (by norm_num)),hj⟩
  obtain ⟨hi,hj⟩ := width_step_of_convex hv hH hb hr ht h hl.2
  exact ⟨hj,hi.trans (le_mul_of_one_le_left (hw.le.trans hi) hR)⟩

end TetrominoDeposition.Sh.Link.MarkRanges
