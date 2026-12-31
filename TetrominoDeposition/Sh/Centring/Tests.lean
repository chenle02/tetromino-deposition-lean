/-
Le Chen. P:sh-chord. The three junction tests and their heights without symmetry. Book,
Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Mean
public import TetrominoDeposition.Sh.MarkRanges.Tests
public import TetrominoDeposition.Cell.JunctionPoint

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Split

open Graphical Cell Cell.Chord

open Cell.Junction (first tests tests_card exists_split last_score)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} {N : Ω → Counts} {M : Ω → Marks} {g : ℝ → ℝ} {h : TailParameters}
  {n : Counts} {b : Marks} {T d : Time} {x : ℤ} {a u o ν p q R A S W w L : ℝ}

lemma test_slopes (hv : ConvexOn ℝ univ g)
    (hw : |u| < a) (hl : 0 < L) (hs : 0 < S)
    (hr : 10000 ≤ R) (hn : supportedAt g u ν) (hi : w ∈ tests g a u L S) :
    rangeSlope g a u L S R w := by
  have hp : 1 ≤ R := by linarith
  rcases Finset.mem_insert.mp hi with rfl|hy
  · exact MarkRanges.own_slope_of_convex hv hw hl hs hp
  exact (MarkRanges.level_pair_of_convex hv hw hl hs hr hn le_rfl (one_le_pow₀ hp)).1 w hy

lemma distance (hv : ConvexOn ℝ univ g)
    (hw : |u| < a) (hl : 0 < L) (hs : 0 < S) (hn : supportedAt g u ν)
    {e y : ℝ} (hg : ∀ w ∈ tests g a u L S, tiltGain g u w L y ≤ e) :
    S/2 * (|y-ν*L|/width g a L u S) ≤ S/2 + e := by
  have h₀ := hg u (Finset.mem_insert_self _ _)
  have hp : 0 ≤ e := by simpa [tiltGain] using h₀
  let D := 1+2*e/S
  have hd : 0 < D := by unfold D; positivity
  have ht := (MarkRanges.level_pair_of_convex hv hw hl hs (le_refl 10000) hn le_rfl
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10000))).2 (ν*L+(y-ν*L)/D)
      (fun w h => short_gain hn hl.le le_rfl hp hs (hg w (Finset.mem_insert_of_mem h)))
  rw [one_mul] at ht
  have hm := supported_mem hn hl.le hs.le a
  have h₁ := Slope.width_pair hv hw hl hs hm ht
  have h₂ := Slope.width_pair hv hw hl hs ht hm
  have hb : |(y-ν*L)/D| ≤ width g a L u S :=
    abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  rw [abs_div,abs_of_pos hd] at hb
  have hw' := (div_pos hs ((abs_nonneg _).trans_lt hw)).trans_le (Slope.width_lower hv hw hl hs)
  have hm' : |y-ν*L|/width g a L u S ≤ D :=
    (div_le_iff₀ hw').mpr (by rw [mul_comm D]; exact (div_le_iff₀ hd).mp hb)
  calc
    _ ≤ S/2*D := by gcongr
    _ = _ := by unfold D; field_simp

lemma test_height (ho : RangeOrder h q R A) (hv : ConvexOn ℝ univ g)
    (hu : |u| < a) (ht : 1 ≤ L)
    (hw : rangeSlope g a u L (heightScale h g a u L 1) R w) :
    heightScale h g a w L 1 ≤ 16*heightScale h g a u L 1 := by
  let Y := heightScale h g a u L 1
  have hb := Slope.envelope_controlled ho.valid hv hw.1 ht
  obtain ⟨hs,hr⟩ := root_exists (Slope.envelope_controlled ho.valid hv hu ht) (le_refl 1)
  obtain ⟨hs',hr'⟩ := root_exists hb (le_refl 1)
  have hy : 0 < Y := zero_lt_one.trans_le hs
  have h₀ : h.ε ≤ 1/2 := by linarith only [ho.valid.hδ,ho.valid.room]
  have hh : (16:ℝ)^h.ε ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16) h₀).trans ?_
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    norm_num
  have hc : envelope h g a w L Y ≤ 4*Y := by
    have ha : Y = envelope h g a u L Y := by simpa only [one_mul,Y,heightScale] using hr
    exact (Cell.Junction.compare ho hu (zero_lt_one.trans_le ht) hw).trans_eq (congrArg (4*·) ha.symm)
  refine root_test hb zero_lt_one (zero_lt_one.trans_le hs') hr'.le
    (show 0 < 16*Y by positivity) ?_
  rw [one_mul]
  exact (hb.growth Y 16 hy (by norm_num)).trans
    ((mul_le_mul hh hc (zero_le_one.trans (hb.lower _ hy)) (by norm_num)).trans_eq (by ring))

lemma whole_height (hh : h.Valid) (hv : ConvexOn ℝ univ g)
    (hu : |u| < a) (ht : 1 ≤ L)
    {t : ℝ} (hl : L ≤ t) (hh' : t ≤ 2*L) :
    heightScale h g a u t 1 ≤ 2*heightScale h g a u L 1 := by
  have hp := zero_lt_one.trans_le ht
  have ht' := hp.trans_le hl
  have hf := Slope.envelope_ratios hh hv hu ht (le_refl 1) hl
  have hz := (root_exists (Slope.envelope_controlled hh hv hu (ht.trans hl)) (le_refl 1)).1
  have hs : 0 < heightScale h g a u t 1 := zero_lt_one.trans_le hz
  have h₁ := Real.rpow_le_rpow_of_exponent_ge (div_pos hp ht') ((div_le_one ht').mpr hl)
    hh.room
  rw [Real.rpow_one] at h₁
  have hg := ((le_div_iff₀ ht').mpr (by linarith : (1:ℝ)/2*t ≤ L)).trans (h₁.trans hf.1)
  linarith only [(le_div_iff₀ hs).mp hg]

end TetrominoDeposition.Sh.Link.Centring.Split
