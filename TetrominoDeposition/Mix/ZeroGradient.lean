/-
Le Chen. E:power-gradient at every fraction in [0,1], with the constant of the book, and its
form for `ZeroStationary` at every slope, age and bond. Book, Chapter 14, E:power-gradient.
-/
module

public import TetrominoDeposition.Mix.ZeroFlow
import TetrominoDeposition.Speed.GradientMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Cell ZeroScore
open Ages (Diagram)
open Frac (value MixNoise)

/-- For a diagram the moment of the gradient is the same at every bond. -/
lemma moment_site {S : Type*} [MeasurableSpace S] (X : Diagram S) (v t : ℝ) (i : ℤ) :
    ∫ ω, |X.gradient 0 t v i ω - v| ∂X.law = ∫ ω, |X.gradient 0 t v 0 ω - v| ∂X.law := by
  have hL := (scoreLaws.2.2 (cellLaw X.α) S X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks)).1 i
  have hΦ : Measurable (fun T : ScoreField =>
      |X.d * bond T (X.slab 0 t) (v / X.d) 0 - v|) :=
    continuous_abs.measurable.comp ((measurable_const.mul (bond_meas _ _ 0)).sub_const _)
  have hI := (hL.comp hΦ).integral_eq
  have e₁ : (fun ω => |X.gradient 0 t v i ω - v|) =
      (fun T : ScoreField => |X.d * bond T (X.slab 0 t) (v / X.d) 0 - v|) ∘
        (fun ω => shift i (scores (X.N ω) ((marks ∘ X.B) ω))) := by
    funext ω
    simp only [Function.comp, Diagram.gradient, bond, shift, zero_add, add_comm 1 i]
  have e₂ : (fun ω => |X.gradient 0 t v 0 ω - v|) =
      (fun T : ScoreField => |X.d * bond T (X.slab 0 t) (v / X.d) 0 - v|) ∘
        (fun ω => scores (X.N ω) ((marks ∘ X.B) ω)) := by
    funext ω
    simp only [Function.comp, Diagram.gradient]
  rw [e₁, e₂]
  exact hI

/-- **E:power-gradient** at every fraction in [0,1], for the gradient with the slope removed. -/
theorem gradient_speed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {W : Ω → Noise} (h : MixNoise α P N W) {g : ℝ → ℝ}
    (hg : IsSpeed α g) (v : ℝ) (y : ℤ) (s : Time) :
    ∫ ω, |value √(α : ℝ) (N ω) (W ω) v (y+1) s - value √(α : ℝ) (N ω) (W ω) v y s| ∂P ≤
      4 * g v + 2 * |v| := by
  obtain ⟨f,hf,cont⟩ := speed_family
  obtain rfl := speed_unique hg (hf α)
  have key := ZeroScore.transfer (fun _ : Fin 2 => v) ![y,y+1] s (F := fun x => |x 1 - x 0 + 0|)
    (by fun_prop) (growth_abs · 0) (R := fun β => 4 * f β v + 2 * |v|)
    (((cont v).const_mul 4).add continuous_const) (fun S _ X => ?_) h
  · simpa using key
  · have e : f X.α = X.speed := speed_unique (hf X.α) (speed_diagram X)
    have b := (Speed.gradientMoment S X v s s.2).2
    rw [← moment_site X v s y] at b
    rw [e]
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun ω => ?_))) b
    simp only [gradient_score, add_sub_cancel_right, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise}

lemma line_value_ae (h : BrownianClocks P N W) (v t : ℝ) (y : ℤ) :
    (fun ω => evolveAt (N ω) (W ω) v t 0 y) =ᵐ[P]
      fun ω => value √((0 : unitInterval) : ℝ) (N ω) (W ω) v y t.toNNReal := by
  filter_upwards [regular_clocks h] with ω hω
  rw [line_value hω, Icc.coe_zero, Real.sqrt_zero]

lemma line_integrable (h : BrownianClocks P N W) (v t : ℝ) (y : ℤ) :
    Integrable (fun ω => evolveAt (N ω) (W ω) v t 0 y) P := by
  have h' : MixNoise ((0 : unitInterval) : ℝ) P N W := Frac.brownian_mix h
  exact (ZeroScore.score_int h' v y t.toNNReal).congr (line_value_ae h v t y).symm

/-- The first clause of `ZeroStationary`. -/
theorem zero_gradient (h : BrownianClocks P N W) {g : ℝ → ℝ} (hg : IsSpeed 0 g) (v t : ℝ)
    (i : ℤ) :
    let D := fun ω => evolveAt (N ω) (W ω) v t 0 (i + 1) - evolveAt (N ω) (W ω) v t 0 i
    Integrable D P ∧ (∫ ω, |D ω| ∂P) ≤ 4 * g v + 2 * |v| := by
  intro D
  have h' : MixNoise ((0 : unitInterval) : ℝ) P N W := Frac.brownian_mix h
  refine ⟨(line_integrable h v t (i+1)).sub (line_integrable h v t i), ?_⟩
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (gradient_speed h' hg v i t.toNNReal)
  filter_upwards [line_value_ae h v t (i+1), line_value_ae h v t i] with ω h₁ h₂
  simp only [D]
  rw [h₁, h₂]

end TetrominoDeposition.Mix.ZeroRays
