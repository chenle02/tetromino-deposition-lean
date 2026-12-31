/-
Le Chen. Unit (iii) AffineTails lower tail: simultaneous prefix piece reward
bound derived from the first conjunct via `innerBad` over integer boxes of
width `D` around a real centre `c₀`. Off the countable union `prefBadAll`, every
passage piece on `(a, t]` has raw centred reward bounded by
`(A/8 + 9/8) * D + (h/8) * |(y : ℝ) - c₀|`. The outer probability of
`prefBadAll` is bounded by a constant times `exp (-(c₁ * (A/8 + 1)))`, summing
per-box exponential costs without any box-count factor on possibly
non-measurable `innerBad` sets.
-/

module

public import TetrominoDeposition.Speed.AffineTails.FixedInner
public import TetrominoDeposition.Speed.AffineTails.OuterSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

def prefZ (A h : ℝ) (i : ℤ) : ℝ := A / 8 + 1 + (h / 8) * |(i : ℝ)|

def prefBadAll {S : Type*} [MeasurableSpace S] (N : S → Counts) (B : S → Bits)
    (u ν h g D c₀ A : ℝ) (a t : Time) : Set S :=
  ⋃ i : ℤ, innerBad N B u ν h g D (c₀ + (i : ℝ) * D) (prefZ A h i) a t

lemma prefZ_ge_one {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h) (i : ℤ) : 1 ≤ prefZ A h i := by
  unfold prefZ
  have habs : (0 : ℝ) ≤ |(i : ℝ)| := abs_nonneg _
  have hpos : (0 : ℝ) < h / 8 := by linarith only [hh]
  nlinarith only [hA, habs, hpos]

lemma prefBadAll_prob_le {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}
    {u ν h g D c₀ A C₁ c₁ : ℝ} {a t : Time} (hC₁ : 0 ≤ C₁) (hc₁ : 0 < c₁)
    (hA : 0 ≤ A) (hh : 0 < h)
    (hIB : ∀ (m z : ℝ), 1 ≤ z → P.real (innerBad N B u ν h g D m z a t) ≤
      C₁ * Real.exp (-(c₁ * z))) :
    P.real (prefBadAll N B u ν h g D c₀ A a t) ≤
      (2 * C₁ / (1 - Real.exp (-(c₁ * h / 8)))) *
        Real.exp (-(c₁ * (A / 8 + 1))) := by
  have hc₂ : 0 < c₁ * h / 8 := by positivity
  have hE : ∀ i : ℤ, P.real (innerBad N B u ν h g D (c₀ + (i : ℝ) * D) (prefZ A h i) a t) ≤
      C₁ * Real.exp (-(c₁ * (A / 8 + 1) + (c₁ * h / 8) * |(i : ℝ)|)) := by
    intro i
    have hbox := hIB (c₀ + (i : ℝ) * D) (prefZ A h i) (prefZ_ge_one hA hh i)
    have he : c₁ * prefZ A h i = c₁ * (A / 8 + 1) + (c₁ * h / 8) * |(i : ℝ)| := by
      unfold prefZ
      ring
    rw [he] at hbox
    exact hbox
  have hcost := prob_real_iUnion_int_le (P := P)
    (E := fun i : ℤ => innerBad N B u ν h g D (c₀ + (i : ℝ) * D) (prefZ A h i) a t)
    (f := fun i : ℤ => C₁ * Real.exp (-(c₁ * (A / 8 + 1) + (c₁ * h / 8) * |(i : ℝ)|)))
    (fun i => mul_nonneg hC₁ (Real.exp_pos _).le)
    (summable_C_exp_abs hC₁ hc₂) hE
  have hsum := tsum_C_exp_neg_add_abs_le (C := C₁) (c₁ := c₁) (c₂ := c₁ * h / 8)
    (A := A / 8 + 1) hC₁ hc₂
  exact le_trans hcost hsum

lemma exists_width_box_index {D : ℝ} (hD : 0 < D) (c₀ y : ℝ) :
    ∃ i : ℤ, c₀ + (i : ℝ) * D ≤ y ∧ y ≤ c₀ + (i : ℝ) * D + D := by
  refine ⟨Int.floor ((y - c₀) / D), ?_⟩
  have h1 := Int.floor_le ((y - c₀) / D)
  have h2 := Int.lt_floor_add_one ((y - c₀) / D)
  have hmul1 := mul_le_mul_of_nonneg_right h1 hD.le
  have hmul2 := mul_lt_mul_of_pos_right h2 hD
  have hcancel : ((y - c₀) / D) * D = y - c₀ := div_mul_cancel₀ _ (ne_of_gt hD)
  rw [hcancel] at hmul1 hmul2
  constructor <;> nlinarith only [hmul1, hmul2]

lemma rc_le_of_not_mem_prefBadAll {S : Type*} [MeasurableSpace S] {N : S → Counts}
    {B : S → Bits} {u ν h g D c₀ A : ℝ} {a t : Time} {ω : S}
    (hD : 0 < D) (hh : 0 < h) (hle : h ≤ 1)
    (hω : ω ∉ prefBadAll N B u ν h g D c₀ A a t)
    {x y q : ℤ} (hpass : passage (N ω) (marks (B ω)) a t x y = (↑q : WithBot ℤ)) :
    (q : ℝ) + u * ((x : ℝ) - y) - ((t : ℝ) - a) * g ≤
      (A / 8 + 9 / 8) * D + (h / 8) * |(y : ℝ) - c₀| := by
  obtain ⟨i, hi1, hi2⟩ := exists_width_box_index hD c₀ (y : ℝ)
  have hnot_i : ω ∉ innerBad N B u ν h g D (c₀ + (i : ℝ) * D) (prefZ A h i) a t := by
    intro hm
    exact hω (Set.mem_iUnion.mpr ⟨i, hm⟩)
  have hinner := innerW_le_of_not_mem_innerBad hnot_i hi1 hi2 hpass
  unfold innerW prefZ at hinner
  have hpen : (0 : ℝ) ≤ (h / 2) * |(x : ℝ) - (y : ℝ) - ν * ((t : ℝ) - a)| :=
    mul_nonneg (by linarith only [hh]) (abs_nonneg _)
  have hdiff : |(y : ℝ) - c₀ - (i : ℝ) * D| ≤ D := by
    rw [abs_le]
    constructor <;> linarith only [hi1, hi2]
  have hdb := abs_le.mp hdiff
  have hyabs1 := neg_abs_le ((y : ℝ) - c₀)
  have hyabs2 := le_abs_self ((y : ℝ) - c₀)
  have hprod : |(i : ℝ) * D| ≤ |(y : ℝ) - c₀| + D := by
    rw [abs_le]
    constructor <;> linarith only [hdb.1, hdb.2, hyabs1, hyabs2]
  have hi_bound : |(i : ℝ)| * D ≤ |(y : ℝ) - c₀| + D := by
    rwa [abs_mul, abs_of_pos hD] at hprod
  have habs_i := mul_le_mul_of_nonneg_left hi_bound (show (0 : ℝ) ≤ h / 8 by linarith only [hh])
  have hDh := mul_le_mul_of_nonneg_right hle hD.le
  nlinarith only [hinner, hpen, habs_i, hDh, hD.le]

end AffineTails
end TetrominoDeposition.Speed
