/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.TimeAllowance
public import TetrominoDeposition.Cell.CappedWidth
public import TetrominoDeposition.Cell.RootOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s t w x y z r ε δ τ q k c : ℝ} {P : TailParameters}
  {F : ℝ → ℝ}

lemma envelope_form (P : TailParameters) (v : ℝ → ℝ) (a w s x : ℝ) :
    envelope P v a w s x = amplitude P a w s * (lifted v a w s x)^P.ε := rfl

lemma envelope_controlled (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (hs : 1 ≤ s) :
    Controlled (envelope P v a w s) P.ε := by
  have h₁ := amplitude_ge hP hw hs
  have h₂ := zero_le_one.trans h₁
  have ht := zero_lt_one.trans_le hs
  have hl (x : ℝ) := zero_le_one.trans (lifted_one v a w s x)
  refine ⟨by linarith [hP.room,hP.hδ],?_,?_,?_⟩
  · exact fun x _ => one_le_mul_of_one_le_of_one_le h₁
      (Real.one_le_rpow (lifted_one _ _ _ _ x) hP.hε.le)
  · intro x y hx hy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hl x)
      (lifted_mono hv he hw ht hx le_rfl hy) hP.hε.le) h₂
  intro x k hx hk
  have hh := Real.rpow_le_rpow (hl (k*x)) (lifted_up hv he hw ht hx hk) hP.hε.le
  rw [Real.mul_rpow (zero_le_one.trans hk) (hl x)] at hh
  simp only [envelope_form]
  linarith [mul_le_mul_of_nonneg_left hh h₂]

end Chord

end TetrominoDeposition.Cell
