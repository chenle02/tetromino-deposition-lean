/-
Le Chen. I4b. The lower deviation estimate at every real age from one on. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.PartsTarget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh.UprightSecants

open Graphical

/-- At ages below two the extra one in the envelope pays the full lower bound. -/
lemma lower.{u} (h₁ : UprightGrowth.{u}) : Decay.Lower.{u} := by
  obtain ⟨c,hc,hl⟩ := h₁.1
  let A := (2 / Real.log 3) ^ (1 / 4 : ℝ)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos (by norm_num) hlog) _
  refine ⟨min c (1/A), lt_min hc (by positivity), ?_⟩
  intro Ω _ P _ N hn t ht
  have hr : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hm : Real.log 3 ≤ Real.log (2 + (t:ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hp := hlog.trans_le hm
  rcases le_total 2 t with ht' | ht'
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hl Ω P N hn t ht' 0).2
  have hs : (t:ℝ) ≤ 2 := by exact_mod_cast ht'
  have hpow : ((t:ℝ) / Real.log (2 + t)) ^ (1 / 4 : ℝ) ≤ A :=
    Real.rpow_le_rpow (by positivity) (div_le_div₀ (by norm_num) hs hlog hm) (by norm_num)
  have hnneg : 0 ≤ Upright.Growth.mad P N t 0 := integral_nonneg fun _ => abs_nonneg _
  exact (mul_le_mul (min_le_right _ _) hpow (by positivity) (by positivity)).trans
    ((div_mul_cancel₀ 1 hA.ne').le.trans (le_add_of_nonneg_right hnneg))

end TetrominoDeposition.Sh.UprightSecants
