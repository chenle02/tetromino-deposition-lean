/- Le Chen. P:sh-chord, B3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.NearTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.ChordEdge.Near
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

/-- Reserve a fixed fraction of the duration after the joining price
has been chosen. -/
lemma reserve {d C : ℝ} (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ e ≤ d ∧ C * e ^ (1/16 : ℝ) ≤ d := by
  have h : Continuous (fun e : ℝ => C * e ^ (1/16 : ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have h0 : C * (0 : ℝ) ^ (1/16 : ℝ) < d := by
    rw [Real.zero_rpow (by norm_num : (1/16 : ℝ) ≠ 0), mul_zero]; exact hd
  have hl : ∀ᶠ e : ℝ in 𝓝[>] 0, e < d := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)
  have hu : ∀ᶠ e : ℝ in 𝓝[>] 0, C * e ^ (1/16 : ℝ) < d :=
    (h.continuousAt.tendsto.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,he,hel,her⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    (hl.and hu)).exists
  exact ⟨e, he, hel.le, her.le⟩

lemma fit_box {c δ s t ρ : ℝ} (hc : 0 < c) (hs : 0 < s) (ht : 0 < t)
    (hρ : 0 < ρ) (htall : 24 ≤ δ*t) (hwidth : ρ*s ≤ δ*t/24) :
    ∃ z : ℤ, 0 ≤ z ∧ ∀ x ∈ Icc z (z + (⌊ρ*s⌋₊ : ℤ)),
      |(x:ℝ) - c*t| ≤ δ*t/12 := by
  let z := ⌈c*t⌉
  have low : c*t ≤ z := Int.le_ceil _
  have high : (z:ℝ) < c*t+1 := Int.ceil_lt_add_one _
  have hz : 0 ≤ z := by exact_mod_cast ((mul_pos hc ht).le.trans low)
  refine ⟨z,hz,?_⟩
  intro x hx
  have hx₁ : (z:ℝ) ≤ x := by exact_mod_cast hx.1
  have hx₂ : (x:ℝ) ≤ z + (⌊ρ*s⌋₊ : ℝ) := by exact_mod_cast hx.2
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le (mul_pos hρ hs).le]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma shorter {v T s r : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) :
    scale μ P N B v T s ≤ scale μ P N B v T r := by
  have hk : 0 ≤ K μ P N B v T := zero_le_one.trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hr (by norm_num : (0:ℝ) ≤ 1/16)) hk

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma fraction {v T r e : ℝ} (he : 0 < e) (hr : 0 < r) :
    scale μ P N B v T (e*r) = e ^ (1/16 : ℝ) * scale μ P N B v T r := by
  rw [scale,scale,Real.mul_rpow he.le hr.le,mul_left_comm]

end TetrominoDeposition.Sh.ChordEdge.Near
