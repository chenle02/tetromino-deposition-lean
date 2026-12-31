/-
Le Chen. The two-thirds identity at a positive inverse root. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorDurationsTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set

namespace TetrominoDeposition.Sh.Duration

variable {g b : ℝ → ℝ} {t T x A : ℝ}

lemma Root.cubic (hr : Root g b) (ht : 0 < t) :
    (g (1 / b t) - g 0) * b t ^ 2 = b t ^ 3 / t := by
  apply (eq_div_iff ht.ne').mpr
  calc
    _ = t * (g (1 / b t) - g 0) * b t ^ 2 := by ring
    _ = _ := by rw [(hr t ht).2]; ring

lemma Root.identity (hr : Root g b) (ht : 0 < t) :
    b t ^ 2 / t ^ (2 / 3 : ℝ) =
      ((g (1 / b t) - g 0) * b t ^ 2) ^ (2 / 3 : ℝ) := by
  have hb := (hr t ht).1
  rw [hr.cubic ht, Real.div_rpow (by positivity) ht.le,
    ← Real.rpow_natCast_mul hb.le, show ((3:ℕ):ℝ) * (2/3) = 2 by norm_num, Real.rpow_two]

/-- Preserve the direction of each comparison, with the corresponding
power of the constant. -/
lemma Root.comparisons (hr : Root g b) (ht : 0 < t) (hA : 0 < A) :
    (b t ^ 2 ≤ A ^ (2 / 3 : ℝ) * t ^ (2 / 3 : ℝ) ↔
      g (1 / b t) - g 0 ≤ A * (1 / b t) ^ 2) ∧
    (A ^ (2 / 3 : ℝ) * t ^ (2 / 3 : ℝ) ≤ b t ^ 2 ↔
      A * (1 / b t) ^ 2 ≤ g (1 / b t) - g 0) := by
  have hb := (hr t ht).1
  have hp : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  have hq : 0 ≤ (g (1 / b t) - g 0) * b t ^ 2 := by
    rw [hr.cubic ht]
    positivity
  have he : A * (1 / b t) ^ 2 = A / b t ^ 2 := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  have hw : 0 < b t ^ 2 := by positivity
  constructor
  · rw [← div_le_iff₀ hp, hr.identity ht, Real.rpow_le_rpow_iff hq hA.le (by norm_num),
      he, le_div_iff₀ hw]
  · rw [← le_div_iff₀ hp, hr.identity ht, Real.rpow_le_rpow_iff hA.le hq (by norm_num),
      he, div_le_iff₀ hw]

/-- Every nonzero argument up to the reciprocal at T occurs at an age
at least T. Monotonicity of the root is unnecessary. -/
lemma Root.hit (hr : Root g b) (hc : ContinuousOn b (Ioi 0)) (ht : Tendsto b atTop atTop)
    (hT : 0 < T) (hx : 0 < x) (hxT : x ≤ 1 / b T) :
    ∃ s : ℝ, T ≤ s ∧ 1 / b s = x := by
  have hbt : b T ≤ 1 / x := by
    rw [le_div_iff₀ hx, mul_comm]
    exact (le_div_iff₀ (hr T hT).1).mp hxT
  obtain ⟨U,hU,hbU⟩ := ((eventually_ge_atTop T).and (ht.eventually_ge_atTop (1/x))).exists
  obtain ⟨s,hs,hbs⟩ := intermediate_value_Icc hU
    (hc.mono fun y hy => mem_Ioi.mpr (hT.trans_le hy.1)) ⟨hbt,hbU⟩
  exact ⟨s,hs.1,by rw [hbs,one_div_one_div]⟩

lemma Root.small (hr : Root g b) (ht : Tendsto b atTop atTop) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ s : ℝ, T ≤ s → |1 / b s| ≤ δ := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (1/δ))
  refine ⟨max 1 U, le_max_left _ _, ?_⟩
  intro s hs
  have hb := (hr s (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs))).1
  rw [abs_of_pos (one_div_pos.mpr hb)]
  exact (one_div_le_one_div_of_le (one_div_pos.mpr hd)
    (hU s ((le_max_right _ _).trans hs))).trans_eq (one_div_one_div δ)

end TetrominoDeposition.Sh.Duration
