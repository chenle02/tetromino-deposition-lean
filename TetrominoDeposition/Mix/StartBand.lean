/-
Le Chen. `StartBand` from `ExitBand`. The exponential is convex, so on
[0,1] it lies below its chords, and both bounds of E:exit-band become linear in the time.
-/
module

public import TetrominoDeposition.Mix.StartBandTarget
public import TetrominoDeposition.Mix.ExitBandTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

/-- The chord of the exponential over [0, a], read at x a. -/
lemma exp_chord (a : ℝ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (x * a) ≤ 1 - x + x * Real.exp a := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ a)
    (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 x)
  simpa [smul_eq_mul] using h

theorem startBand_of.{w} (h : ExitBand.{w}) : StartBand.{w} := by
  intro α Ω _ P _ N B hc H hH t ht
  obtain ⟨hL, hz, hp⟩ := h α Ω P N B hc H hH t
  refine ⟨hL, ?_⟩
  have ht0 : (0 : ℝ) ≤ t := t.2
  rcases α.2.1.eq_or_lt with h0 | h0
  · rw [hz h0.symm]
    have h1 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
    have h2 : 1 ≤ (Real.exp 2 - 1) / 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact ⟨mul_le_of_le_one_left ht0 h1, le_mul_of_one_le_left ht0 h2⟩
  · obtain ⟨hl, hu⟩ := hp h0
    have hx : 0 ≤ (α : ℝ) * t := mul_nonneg h0.le ht0
    constructor
    · refine le_trans ?_ hl
      rw [le_div_iff₀ h0]
      have e := exp_chord (-1) hx ht
      rw [mul_neg_one] at e
      linarith
    · refine hu.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have e := exp_chord 2 hx ht
      rw [mul_comm _ (2 : ℝ)] at e
      linarith

end TetrominoDeposition.Mix
