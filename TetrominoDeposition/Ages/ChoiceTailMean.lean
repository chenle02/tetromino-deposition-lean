/-
Le Chen. Moving a selected start's tail from a deterministic centre to the mean. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.ChoiceTailUnits
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → ℝ} {a c C M w : ℝ}

lemma choice_tail_mean (hf : AEMeasurable f P) (hc : 0 < c) (hM : 1 ≤ M) (hw : 0 < w)
    (ht : ∀ t : ℝ, 1 ≤ t → P.real {ω | t*((M+4)*w) < |f ω-a|} ≤ 2*C*Real.exp (-c*t)) :
    Integrable f P ∧ ∀ t : ℝ, 1 ≤ t →
      P.real {ω | (t*choiceScale c C M)*w < |f ω - ∫ x, f x ∂P|} ≤
        2*C*Real.exp (-c*t) := by
  have hb := mul_pos (show 0 < M+4 by linarith only [hM]) hw
  have hd : AEMeasurable (fun ω => f ω-a) P := hf.sub aemeasurable_const
  have ha : AEMeasurable (fun ω => |f ω-a|) P :=
    continuous_abs.measurable.comp_aemeasurable hd
  obtain ⟨hi,_,hm,_⟩ := tail_moments ha (Eventually.of_forall fun _ => abs_nonneg _) hc hb ht
  have hi' : Integrable (fun ω => f ω-a) P := by
    apply (integrable_norm_iff hd.aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs] using hi
  have hf' : Integrable f P := by
    have h : Integrable (fun ω => (f ω-a)+a) P := hi'.add (integrable_const _)
    simpa only [sub_add_cancel] using h
  have he := abs_integral_le_integral_abs (μ := P) (f := fun ω => f ω-a)
  rw [integral_sub hf' (integrable_const a),integral_const,probReal_univ,one_smul,
    abs_sub_comm] at he
  refine ⟨hf',?_⟩
  intro t ht'
  have hle := le_mul_of_one_le_left
    (mul_nonneg (tailMomentConstant_pos c (2*C)).le hb.le) ht'
  refine (measureReal_mono ?_).trans (ht t ht')
  intro ω hω
  change (t*choiceScale c C M)*w < |f ω - ∫ x, f x ∂P| at hω
  change t*((M+4)*w) < |f ω-a|
  unfold choiceScale at hω
  linarith only [hω,hle,he.trans hm,abs_sub_le (f ω) a (∫ x, f x ∂P)]

end TetrominoDeposition.Ages.Diagram
