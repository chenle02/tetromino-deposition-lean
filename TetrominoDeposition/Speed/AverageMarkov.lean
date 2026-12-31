/-
Le Chen. The Markov bound for clause (c). Every site has the law of site 0
(translation of the score field), and the mean absolute gradient at site 0 is
at most a constant depending only on (α, u) (E:power-gain-rate via
`gradient_abs_le` and the generator's launch bound). So one level K, chosen
from (α, u, J, ε), makes the exceedance probability at most ε at every age.
-/
module

public import TetrominoDeposition.Speed.GradientMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

/-- A bound, uniform in the age, on the mean absolute gradient at a site. -/
def gradBound (α : unitInterval) (u : ℝ) : ℝ :=
  2 * Real.sqrt α * (2 * (1 + 2 * (bondCost α + |u / Real.sqrt α|)) / α)

lemma gradBound_nonneg {α : unitInterval} (hα : 0 < (α : ℝ)) (u : ℝ) : 0 ≤ gradBound α u := by
  have hb : 0 ≤ bondCost α := by unfold bondCost; positivity
  unfold gradBound
  positivity

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Translation: the absolute gradient at site i has the mean it has at site 0. -/
lemma site_abs_eq (u t : ℝ) (i : ℤ) :
    ∫ ω, |X.gradient 0 t u i ω| ∂X.law = ∫ ω, |X.gradient 0 t u 0 ω| ∂X.law := by
  have hL := (scoreLaws.{v}.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks)).1 i
  have hΦ : Measurable (fun T : ScoreField => |X.d * bond T (X.slab 0 t) (u / X.d) 0|) :=
    continuous_abs.measurable.comp (measurable_const.mul (bond_meas _ _ 0))
  have hI := (hL.comp hΦ).integral_eq
  have e1 : (fun ω => |X.gradient 0 t u i ω|) =
      (fun T : ScoreField => |X.d * bond T (X.slab 0 t) (u / X.d) 0|) ∘
        (fun ω => shift i (scores (X.N ω) ((marks ∘ X.B) ω))) := by
    funext ω
    simp only [Function.comp, Diagram.gradient, bond, shift, zero_add, add_comm 1 i]
  have e2 : (fun ω => |X.gradient 0 t u 0 ω|) =
      (fun T : ScoreField => |X.d * bond T (X.slab 0 t) (u / X.d) 0|) ∘
        (fun ω => scores (X.N ω) ((marks ∘ X.B) ω)) := by
    funext ω
    simp only [Function.comp, Diagram.gradient]
  rw [e1, e2]
  exact hI

lemma site_abs_le (u : ℝ) (i : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, |X.gradient 0 t u i ω| ∂X.law ≤ gradBound X.α u := by
  have hd0 : 0 < X.d := d_pos X
  have hdrift : 0 ≤ X.drift := by
    unfold Diagram.drift
    exact mul_nonneg hd0.le (div_nonneg (sub_nonneg.mpr X.α.property.2) X.pos.le)
  have hr := (rateAt_bounds X u ht).2
  have h := gradient_abs_le X u ht
  rw [site_abs_eq]
  have : 2 * X.d * rateAt X u t ≤ gradBound X.α u := by
    unfold gradBound
    have e : X.d = Real.sqrt X.α := rfl
    rw [← e]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  linarith

/-- The Markov bound at one age, summed over J. -/
lemma exceed_le (u : ℝ) (J : Finset ℤ) {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) :
    (X.law {ω | ∃ i ∈ J, K < |X.gradient 0 t u i ω|}).toReal ≤
      J.card * gradBound X.α u / K := by
  have hsub : {ω | ∃ i ∈ J, K < |X.gradient 0 t u i ω|} ⊆
      ⋃ i ∈ J, {ω | K ≤ |X.gradient 0 t u i ω|} := by
    intro ω ⟨i, hi, h⟩
    exact mem_biUnion hi h.le
  have hmark (i : ℤ) : X.law.real {ω | K ≤ |X.gradient 0 t u i ω|} ≤ gradBound X.α u / K := by
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := X.law)
      (Eventually.of_forall fun ω => abs_nonneg (X.gradient 0 t u i ω))
      (gradient_integrable X 0 t u i).abs K
    rw [le_div_iff₀ hK]
    linarith [site_abs_le X u i ht]
  calc (X.law {ω | ∃ i ∈ J, K < |X.gradient 0 t u i ω|}).toReal
      = X.law.real {ω | ∃ i ∈ J, K < |X.gradient 0 t u i ω|} := rfl
    _ ≤ X.law.real (⋃ i ∈ J, {ω | K ≤ |X.gradient 0 t u i ω|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ J, X.law.real {ω | K ≤ |X.gradient 0 t u i ω|} :=
        measureReal_biUnion_finset_le J _
    _ ≤ ∑ _i ∈ J, gradBound X.α u / K := Finset.sum_le_sum fun i _ => hmark i
    _ = J.card * gradBound X.α u / K := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

end TetrominoDeposition.Speed
