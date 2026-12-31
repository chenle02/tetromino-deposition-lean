/-
Le Chen. Spatial first moment of the pinned score. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PinnedInputDef
public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Ages.ScoreInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a H u z : ℝ}

lemma pin_step (h : LineInput.{v}) (hg : X.GradientInput a H) (hu : |u| ≤ a)
    (hz : 0 ≤ z) (i : ℤ) :
    (∫ ω, |X.score 0 z u (i+1) ω - X.score 0 z u i ω| ∂X.law) ≤ H := by
  have hm (j : ℤ) : Measurable (fun S : ℝ → ℝ → ℤ → ℝ => S z u j) :=
    measurable_id.eval.eval.eval
  have he := ((X.score_field_law h 0 i).comp
    (continuous_abs.measurable.comp ((hm 1).sub (hm 0)))).integral_eq
  simp only [comp_apply,Pi.sub_apply,zero_add,add_comm (1:ℤ) i] at he
  refine he.trans_le ?_
  have hx (ω : Ω) : X.score 0 z u 1 ω - X.score 0 z u 0 ω = X.gradient 0 z u 0 ω - u := by
    simpa only [zero_add] using X.score_diff 0 z u 0 ω
  simp_rw [hx]
  exact ((hg u hu).1 z hz).2

/-- Sum the first moments along the integer segment in increasing order. -/
lemma pin_abs (h : LineInput.{v}) (hg : X.GradientInput a H) (hu : |u| ≤ a)
    (hz : 0 ≤ z) (x : ℤ) :
    (∫ ω, |X.pinScore u z x ω| ∂X.law) ≤ H*|(x:ℝ)| := by
  have hi := X.score_integrable h 0 z u
  have hb (y : ℤ) (n : ℕ) :
      (∫ ω, |X.score 0 z u (y+n) ω - X.score 0 z u y ω| ∂X.law) ≤ H*(n:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, Nat.cast_succ, mul_add, mul_one, add_comm (H*_)]
      have hj := pin_step h hg hu hz (y+n)
      refine le_trans ?_ (add_le_add hj ih)
      have hi₁ := ((hi (y+n+1)).sub (hi (y+n))).abs
      have hi₂ := ((hi (y+n)).sub (hi y)).abs
      refine le_trans ?_ (integral_add hi₁ hi₂).le
      exact integral_mono ((hi (y+n+1)).sub (hi y)).abs (hi₁.add hi₂)
        (fun ω => abs_sub_le (X.score 0 z u (y+n+1) ω) (X.score 0 z u (y+n) ω)
          (X.score 0 z u y ω))
  unfold pinScore
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  rcases le_total 0 x with hx | hx
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hx, zero_add] using hb 0 x.natAbs
  · simp_rw [abs_sub_comm (X.score 0 z u x _)]
    simpa only [Int.natCast_natAbs, abs_of_nonpos hx, add_neg_cancel] using hb x x.natAbs

end TetrominoDeposition.Ages.Diagram
