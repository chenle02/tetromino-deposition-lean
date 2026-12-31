/-
Le Chen. P:sh-chord A3, Chapter 20. L:power-ranges (Chapter 14), tiling at the local width for an
asymmetric speed. Adapted from Cell/WidthFraction and StripRatio.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Window

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

lemma width_fraction_jar (ho : RangeOrder H q R A)
    (hv : ConvexOn ℝ univ v)
    (hs : rangeSlope v a b L h R w) (hh : 0 < h)
    (hW : 1 ≤ width v a L b h) (hx : 0 < X) (hl : X ≤ L)
    (he : a ≤ e) (he' : e ≤ A*h) :
    let W := width v a L b h
    let D := width v a X w e
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η*W ≤ D ∧ D ≤ R^6*(η*W) := by
  intro W D
  have ha := (abs_nonneg w).trans_lt hs.1
  have h₁ : 1 ≤ D := ((one_le_div ha).mpr he).trans (Slope.width_lower hv hs.1 hx (ha.trans_le he))
  have h₂ : 1 ≤ R^5 := one_le_pow₀ ho.period
  have h₃ := (Slope.lifted_mono hv hs.1 hx (ha.trans_le he) hl he').trans
    (Slope.lifted_up hv hs.1 (hx.trans_le hl) hh ho.big)
  have h₄ : lifted v a w L h ≤ R^5*W :=
    max_le (one_le_mul_of_one_le_of_one_le h₂ hW) hs.2.2
  have h₅ : D ≤ R^6*W := by
    refine ((le_max_right 1 D).trans h₃).trans ?_
    refine (mul_le_mul ho.base_le h₄ (zero_le_one.trans (lifted_one _ _ _ _ _))
      (zero_le_one.trans ho.period)).trans_eq ?_
    ring
  rcases le_total W D with h|h
  · exact ⟨1,zero_lt_one,le_rfl,by simpa using h,by simpa using h₅⟩
  have hw₀ := zero_lt_one.trans_le hW
  refine ⟨D/W,div_pos (zero_lt_one.trans_le h₁) hw₀,(div_le_one hw₀).mpr h,?_⟩
  rw [div_mul_cancel₀ _ hw₀.ne']
  exact ⟨le_rfl,le_mul_of_one_le_left (zero_le_one.trans h₁) (one_le_pow₀ ho.period)⟩

lemma strip_ratio_jar (hv : ConvexOn ℝ univ v)
    (ho : RangeOrder H q R A) (hw : |w| < a) (hx : 1 ≤ X) (hL : X ≤ L)
    (hη : 0 < η) (hp : 1 ≤ p) (hh : 0 < h) (hr : 1 ≤ r)
    (he : e = pieceTolerance L (A*h) X)
    (hs : h = r*envelope H v a b L h)
    (hu : envelope H v a w X e ≤
      4*η^H.ε*(X/L)^((1:ℝ)/2-H.δ)*envelope H v a b L h) :
    10000000*(envelope H v a w X (p*e)/(p*e)) ≤ stripRatio H A r η (X/L) p := by
  have hr' := zero_lt_one.trans_le hr
  have hp' := zero_lt_one.trans_le hp
  have ha := zero_lt_one.trans_le ho.big
  have hx' := zero_lt_one.trans_le hx
  have hl := hx'.trans_le hL
  have hρ := div_pos hx' hl
  have he' : 0 < e := he.symm ▸ tolerance_pos (mul_pos ha hh) hx' hl
  have heq : envelope H v a b L h = h/r := by
    exact (eq_div_iff hr'.ne').mpr ((mul_comm _ _).trans hs.symm)
  have h₁ := (Slope.envelope_controlled ho.valid hv hw hx).growth e p he' hp
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hp'.le _))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂ (mul_pos hp' he').le)
    (by norm_num : (0:ℝ) ≤ 10000000)).trans_eq ?_
  rw [heq,he,pieceTolerance,stripRatio,show (1:ℝ)/4-H.δ = (1/2-H.δ)-1/4 by ring,
    Real.rpow_sub hρ (1/2-H.δ) (1/4),Real.rpow_sub hp',Real.rpow_one]
  field_simp
  ring

end TetrominoDeposition.Sh.Link.MarkRanges
