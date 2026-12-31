/- Le Chen. V.4. Place the two meetings relative to the
prescribed pre-faces at 0.40T, 0.45T and 0.49T. -/
module

public import TetrominoDeposition.Sh.CutMass.Site.Splice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Site

open Graphical Shells Anchor

def faceAt (T : Time) (x : ℝ) := pre (T - x.toNNReal)

lemma age_face {T : Time} {x : ℝ} (h : x ∈ Icc 0 (T : ℝ)) :
    time (faceAt T x) + T = x := by
  change -((T - x.toNNReal : Time) : ℝ) + T = x
  rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr h.2),Real.coe_toNNReal _ h.1]
  ring

private lemma by_time {a b : Layer} {T : Time} (h : time a + T < time b + T) : a ≤ b :=
  Prod.Lex.toLex_le_toLex.mpr (.inl (lt_of_add_lt_add_right h))

lemma faces {T : Time} {a b : Layer}
    (ha : time a + T ∈ Ioo (2*(T : ℝ)/5) (9*(T : ℝ)/20))
    (hb : time b + T ∈ Ioo (9*(T : ℝ)/20) (49*(T : ℝ)/100)) :
    faceAt T (2*(T : ℝ)/5) ≤ a ∧ faceAt T (9*(T : ℝ)/20) ∈ Icc a b ∧
      b ≤ faceAt T (49*(T : ℝ)/100) ∧ faceAt T (49*(T : ℝ)/100) ≤ post 0 := by
  have hT : 0 ≤ (T : ℝ) := T.2
  have hl := age_face (T := T) (x := 2*(T : ℝ)/5) ⟨by linarith,by linarith⟩
  have hc := age_face (T := T) (x := 9*(T : ℝ)/20) ⟨by linarith,by linarith⟩
  have hr := age_face (T := T) (x := 49*(T : ℝ)/100) ⟨by linarith,by linarith⟩
  exact ⟨by_time (hl.trans_lt ha.1),⟨by_time (ha.2.trans_eq hc.symm),
    by_time (hc.trans_lt hb.1)⟩,by_time (hb.2.trans_eq hr.symm),
    (pre_le_post _).trans (post_zero _)⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Site
