/-
Le Chen. Shift both suffix gradients by the same deterministic time. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CrossLaw
public import TetrominoDeposition.Ages.ScoreInput
public import TetrominoDeposition.Cell.AgeDifference

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ages.Diagram

open Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)
  {a H u T t z : ℝ}

lemma gradient_suffix_field (h : LineInput.{v}) (u e : ℝ) (hz : 0 ≤ z) :
    IdentDistrib (fun ω (p : Iic e) => X.gradient (e+z-p) p u 0 ω)
      (fun ω (p : Iic e) => X.gradient (e-p) p u 0 ω) X.law X.law := by
  let G := fun (S : ScoreField) (p : Iic e) =>
    X.d * bond S (X.slab (e-p) p) (u/X.d) 0
  have hm : Measurable G := Measurable.of_eval fun _ =>
    measurable_const.mul (bond_meas _ _ _)
  have hi := (h.2.2.2.2.1.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks) (X.physical z)).2.comp (hm.comp measurable_snd)
  have he : (fun ω (p : Iic e) => X.gradient (e+z-p) p u 0 ω) =
      fun ω => G (laterScores (X.physical z) (scores (X.N ω) (marks (X.B ω)))) := by
    funext ω p
    dsimp only [gradient,G,bond,laterScores]
    rw [X.move_suffix_slab p.property hz]
  rw [he]
  exact hi

lemma gradient_time_law (h : LineInput.{v}) (u t : ℝ) (hz : 0 ≤ z) :
    IdentDistrib (X.gradient z t u 0) (X.gradient 0 t u 0) X.law X.law := by
  have hi := (X.gradient_suffix_field h u t hz).comp (measurable_pi_apply ⟨t,le_rfl⟩)
  simpa only [comp_def, add_sub_cancel_left, sub_self] using hi

/-- Compare three ages ending at t+z, translating the original pair as
one field before applying the triangle inequality. -/
lemma gradient_triangle (h : LineInput.{v}) (hg : X.GradientInput a H)
    (hu : |u| ≤ a) (hT : 0 ≤ T) (ht : T ≤ t) (hz : 0 ≤ z) :
    X.ageDistance u t T ≤ X.ageDistance u (t+z) t + X.ageDistance u (t+z) T := by
  have hm : Measurable (fun S : Iic t → ℝ => |S ⟨t,le_rfl⟩ - S ⟨T,ht⟩|) :=
    continuous_abs.measurable.comp
      ((measurable_pi_apply (⟨t,le_rfl⟩ : Iic t)).sub (measurable_pi_apply (⟨T,ht⟩ : Iic t)))
  have he := ((X.gradient_suffix_field h u t hz).comp hm).integral_eq
  simp only [comp_apply, add_sub_cancel_left, sub_self] at he
  have hi := (hg u hu).1
  have i₀ := (hi (t+z) (add_nonneg (hT.trans ht) hz)).1
  have i₁ := (X.gradient_time_law h u t hz).integrable_iff.mpr (hi t (hT.trans ht)).1
  have i₂ := (X.gradient_time_law h u T
    (sub_nonneg.mpr (ht.trans (le_add_of_nonneg_right hz)))).integrable_iff.mpr (hi T hT).1
  unfold ageDistance
  rw [← he, add_sub_cancel_left]
  refine le_trans ?_ (integral_add (i₀.sub i₁).abs (i₀.sub i₂).abs).le
  refine integral_mono (i₁.sub i₂).abs ((i₀.sub i₁).abs.add (i₀.sub i₂).abs) ?_
  intro ω
  change |X.gradient z t u 0 ω - X.gradient (t+z-T) T u 0 ω| ≤
    |X.gradient 0 (t+z) u 0 ω - X.gradient z t u 0 ω| +
    |X.gradient 0 (t+z) u 0 ω - X.gradient (t+z-T) T u 0 ω|
  rw [abs_sub_comm (X.gradient 0 (t+z) u 0 ω) (X.gradient z t u 0 ω)]
  exact abs_sub_le _ _ _

end TetrominoDeposition.Ages.Diagram
