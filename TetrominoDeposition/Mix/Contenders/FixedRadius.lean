/-
Le Chen. The power case of L:mix-a52 for pairs in a fixed radius, in the
form that D8 and D9 use. It follows from the case of growing radii. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ContenderTarget
public import TetrominoDeposition.Mix.DiameterTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Contenders

open Ages (Diagram)
open Shells

universe v

/-- A larger radius admits more lists. -/
theorem layout_fits {m : ℕ} {l : Diameter.Layout m} {R U U' : ℝ} (h : l.fits R U) (hU : U ≤ U') :
    l.fits R U' := by
  cases l with
  | free site => exact h
  | pairs ends => exact fun i => ⟨(h i).1.trans hU, (h i).2.trans hU⟩

/-- The radius K A² is below log (2T) A² from the age exp K on, so the constants of the growing
radius with k = 1 serve every fixed K, with a first age that depends on K. -/
theorem uniformDiameter_of_wide (h : UniformWideDiameter.{v}) : UniformDiameter.{v} := by
  intro p K κ hp hK hκ
  obtain ⟨c, hc, H⟩ := h κ hκ
  obtain ⟨C, T₀, hC, hT₀, H⟩ := H p 1 hp
  refine ⟨c, C, max T₀ (Real.exp K), hc, hC, hT₀.trans (le_max_left _ _), ?_⟩
  intro S _ X T A As a hT hA hAs m l hl
  have hT0 : 0 < T := (Real.exp_pos K).trans_le ((le_max_right _ _).trans hT)
  have hlog : K ≤ Real.log (2 * T) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [(le_max_right T₀ (Real.exp K)).trans hT]
  refine H S X T A As a ((le_max_left _ _).trans hT) hA hAs m l (layout_fits hl ?_)
  rw [pow_one]
  gcongr

end TetrominoDeposition.Mix.Contenders
