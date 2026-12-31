/-
Le Chen. Compare the upper and lower power bounds on the physical variance separately
with those on the squared inverse scale. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Duration.RootPowers
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Duration

open Graphical

universe u

variable {b : ℝ → ℝ} {c C t₀ : ℝ}

/-- Square the comparison at one age, retaining the physical units. -/
lemma Heights.column_sq (H : Heights.{u} b c C t₀)
    (hc : 0 < c) (ht₀ : 1 ≤ t₀) (hb : ∀ t : ℝ, 0 < t → 0 < b t)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hN : Clocks P N) (t : Time) (ht : t₀ ≤ (t:ℝ)) :
    c^2 * (b t)^2 ≤ variance (column N t) P ∧
      variance (column N t) P ≤ C^2 * (b t)^2 := by
  obtain ⟨_,_,_,_,_,_,hl,hu⟩ := H Ω P N hN t ht
  have ht' := hb t (zero_lt_one.trans_le (ht₀.trans ht))
  have lo := pow_le_pow_left₀ (mul_pos hc ht').le hl 2
  have hi := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
  rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _)] at lo
  rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _)] at hi
  exact ⟨lo,hi⟩

/-- A bound uniform in the clock space applies in particular to an
actual realization at this universe. Its clock marginal suffices. -/
lemma Heights.variance_upper_iff (H : Heights.{u} b c C t₀)
    (hc : 0 < c) (hC : 0 < C) (ht₀ : 1 ≤ t₀) (hb : ∀ t : ℝ, 0 < t → 0 < b t) :
    VarianceUpper.{u} ↔ ScaleUpper b := by
  constructor
  · rintro ⟨A,T,hA,hT,hV⟩
    obtain ⟨Ω,_,P,_,N,_,hN⟩ := Cell.bits_exist.{u} 1
    refine ⟨A/c^2,max t₀ T,by positivity,ht₀.trans (le_max_left _ _),?_⟩
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
    have he : (t.toNNReal:ℝ) = t := Real.coe_toNNReal t (zero_le_one.trans (hT.trans ht₂))
    have lo := (H.column_sq hc ht₀ hb hN.1 t.toNNReal (ht₁.trans_eq he.symm)).1
    have up := hV Ω P N hN.1 t.toNNReal (ht₂.trans_eq he.symm)
    have hh := lo.trans up
    rw [he] at hh
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity : 0 < c^2)]
    exact hh
  · rintro ⟨A,T,hA,hT,hbnd⟩
    refine ⟨C^2*A,max t₀ T,by positivity,hT.trans (le_max_right _ _),?_⟩
    intro Ω _ P _ N hN t ht
    obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
    rw [mul_assoc]
    exact (H.column_sq hc ht₀ hb hN t ht₁).2.trans
      (mul_le_mul_of_nonneg_left (hbnd _ ht₂) (sq_nonneg _))

/-- The lower bound has its own constants and cutoff. -/
lemma Heights.variance_lower_iff (H : Heights.{u} b c C t₀)
    (hc : 0 < c) (hC : 0 < C) (ht₀ : 1 ≤ t₀) (hb : ∀ t : ℝ, 0 < t → 0 < b t) :
    VarianceLower.{u} ↔ ScaleLower b := by
  constructor
  · rintro ⟨A,T,hA,hT,hV⟩
    obtain ⟨Ω,_,P,_,N,_,hN⟩ := Cell.bits_exist.{u} 1
    refine ⟨A/C^2,max t₀ T,by positivity,ht₀.trans (le_max_left _ _),?_⟩
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
    have he : (t.toNNReal:ℝ) = t := Real.coe_toNNReal t (zero_le_one.trans (hT.trans ht₂))
    have up := (H.column_sq hc ht₀ hb hN.1 t.toNNReal (ht₁.trans_eq he.symm)).2
    have lo := hV Ω P N hN.1 t.toNNReal (ht₂.trans_eq he.symm)
    have hh := lo.trans up
    rw [he] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity : 0 < C^2)]
    exact hh
  · rintro ⟨A,T,hA,hT,hbnd⟩
    refine ⟨c^2*A,max t₀ T,by positivity,hT.trans (le_max_right _ _),?_⟩
    intro Ω _ P _ N hN t ht
    obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hbnd _ ht₂) (sq_nonneg (c:ℝ))).trans
      (H.column_sq hc ht₀ hb hN t ht₁).1

end TetrominoDeposition.Sh.Duration
