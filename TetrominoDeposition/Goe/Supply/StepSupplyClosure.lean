/-
Le Chen. T:goe-flat: the steps of two evolutions in the final units satisfy the
hypotheses of L:goe-step (`StepSupply`), from the bound on one step (`StepTailTarget`). Book,
Chapter 18.
-/
module

public import TetrominoDeposition.Goe.StepSupplyTarget
public import TetrominoDeposition.Goe.Supply.TailMoment
public import TetrominoDeposition.Goe.Supply.WindowLocal
public import TetrominoDeposition.Goe.Supply.SiteMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Goe.Supply

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace S] in
lemma full_window (k : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (y : ℝ) :
    windowOutput k univ H y = fullOutput k H y :=
  (Equiv.Set.univ ℝ).iSup_congr fun _ => rfl

lemma lip_line (p : ℝ) : LipschitzWith ‖p‖₊ fun x : ℝ => p * x :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; rfl

lemma slope_small {h θ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hθ : |θ| ≤ 1) :
    (‖θ‖₊ : ℝ) * h ^ (1 / 3 : ℝ) ≤ 1 := by
  rw [coe_nnNorm, Real.norm_eq_abs]
  have p : h ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hh.le h1 (by norm_num)
  exact (mul_le_mul hθ p (by positivity) zero_le_one).trans_eq (one_mul 1)

/-- The second moments, `CurrentMoments` of Goe/JumpTarget. -/
theorem current_moments (meas : ∀ h : ℝ, 0 < h → Measurable (k h))
    (cont : ∀ h : ℝ, 0 < h → ∀ ω, Continuous (uncurry (k h ω))) (t : StepTail P k 2)
    (hB : LineBrownian Q 2 B) : CurrentMoments P k Q B := by
  obtain ⟨C, hC, H⟩ := step_moment meas cont t 1
  refine ⟨C, hC, fun h θ x hh h1 hθ => ⟨?_, fun a b ha hb => ?_⟩⟩
  · have := H S Q B hB _ _ (lip_line θ) h x hh (slope_small hh h1 hθ) univ isClosed_univ
      (mem_univ x)
    simpa only [full_window] using this
  · have p : 0 < h ^ (2 / 3 : ℝ) := by positivity
    exact H S Q B hB _ _ (lip_line θ) h x hh (slope_small hh h1 hθ) _ isClosed_Icc
      ⟨by linarith, by linarith⟩

omit [IsProbabilityMeasure P] in
/-- The confined maximizers, `ConfinedMaxima` of Goe/JumpTarget. -/
theorem confined_maxima (t : StepTail P k 2) (hB : LineBrownian Q 2 B) :
    ConfinedMaxima P k Q B := by
  obtain ⟨C, n, hC, H⟩ := t 0
  refine ⟨C, n, hC, fun h a ξ hh _ hξ => ?_⟩
  refine le_trans (measure_mono ?_)
    (H S Q B hB 0 (fun _ => 0) (LipschitzWith.const 0) h a ξ hh (by simp) hξ)
  intro q hq good
  refine hq fun y hy => ?_
  have g := good y hy univ isClosed_univ (mem_univ y)
  simp only [add_zero, full_window, mem_univ, true_and, forall_true_left] at g
  exact g

/-- The hypotheses of the comparison on one evolution in the final units. -/
theorem short_evolution {K : Ω → Field} (t : StepTail P (stepsOf K) 2)
    (o : OutputContinuous P (stepsOf K) 2) (e : UnitEvolution P K) (hB : TwoSidedMotion Q B) :
    ShortEvolution P (stepsOf K) Q B where
  kernel :=
    { measurable h _ _ := steps_meas e.evolution h
      continuous h hh _ ω := steps_cont e.evolution hh ω
      translation h b _ _ := steps_shift e.evolution h b }
  output h θ hh _ _ := o S Q B (twoSidedMotion_iff.1 hB) _ _ (lip_line θ) h hh
  mean h θ x hh _ _ :=
    (site_mean e.evolution e.mean o (twoSidedMotion_iff.1 hB) hh θ x).trans (by ring)
  stationary h hh _ := e.evolution.zeroDrift h hh S Q B (twoSidedMotion_iff.1 hB)
  moments := current_moments (fun h _ => steps_meas e.evolution h)
    (fun _ hh ω => steps_cont e.evolution hh ω) t (twoSidedMotion_iff.1 hB)
  agreement := local_agreement t (fun _ hh ω => steps_cont e.evolution hh ω)
    e.evolution.agreement (twoSidedMotion_iff.1 hB) le_rfl 1

/-- **`StepSupply` from the bound on one step.** -/
theorem stepSupply_of_tail (t : StepTailTarget) : StepSupply := by
  intro Ω₁ Ω₂ S _ _ _ P₁ P₂ Q _ _ _ K₁ K₂ B e₁ e₂ rev hB
  have hL := twoSidedMotion_iff.1 hB
  have t₁ := t Ω₁ P₁ _ 2 (fun h _ => steps_meas e₁.evolution h)
    (fun _ hh => steps_cont e₁.evolution hh) e₁.evolution.strip
  have t₂ := t Ω₂ P₂ _ 2 (fun h _ => steps_meas e₂.evolution h)
    (fun _ hh => steps_cont e₂.evolution hh) e₂.evolution.strip
  have cr (h : ℝ) (hh : 0 < h) (ω : Ω₂) : Continuous (uncurry (transposed (stepsOf K₂) h ω)) :=
    (steps_cont e₂.evolution hh ω).comp continuous_swap
  have tr := (t Ω₂ P₂ (transposed (stepsOf K₂)) 2 (fun h _ => measurable_pi_iff.2 fun x =>
    measurable_pi_iff.2 fun y => measurable_pi_iff.1 (measurable_pi_iff.1
      (steps_meas e₂.evolution h) y) x) cr rev.strip).1
  exact
    { first := short_evolution t₁.1 t₁.2 e₁ hB
      second := short_evolution t₂.1 t₂.2 e₂ hB
      confined := confined_maxima t₁.1 hL
      confinedReverse := confined_maxima tr hL
      agreementReverse := local_agreement tr cr rev.agreement hL (by norm_num) 0
      pair := rev.pair S Q B hB }

end TetrominoDeposition.Goe.Supply
