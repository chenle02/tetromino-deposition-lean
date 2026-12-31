/-
Le Chen. Unit 2 of T:power-velocity: the gap estimate passes to fraction zero with the same
constants. The slope and the two ages are fixed, so one moment and three values of the speed
have to converge. Book, Chapter 14, at α = 0.
-/
module

public import TetrominoDeposition.Mix.PowerVelocity.Spread
import TetrominoDeposition.Mix.Frac.Speed
import TetrominoDeposition.Mix.FractionZero
import TetrominoDeposition.Mix.PowerUpperProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.PowerVelocity

universe u

open FractionZero PowerUpperProof

/-- The mean absolute deviations at one age and slope converge along the fractions. -/
lemma dev_limit {α : ℕ → unitInterval} {β : unitInterval} (hα : Tendsto α atTop (𝓝 β))
    {D V : ℕ → ℝ≥0 → ℝ → ℝ} {D' V' : ℝ≥0 → ℝ → ℝ} (h : ∀ n, ScoreSpread.{u} (α n) (D n) (V n))
    (h' : ScoreSpread.{u} β D' V') (s : ℝ≥0) (v : ℝ) :
    Tendsto (fun n => D n s v) atTop (𝓝 (D' s v)) := by
  choose S m P hP G hG using fun n => score_exists.{u} (α n) v
  obtain ⟨S', _, Q, _, G', hG'⟩ := score_exists.{u} β v
  obtain ⟨mn, -, lm⟩ := score_limit_at Frac.fractionLimits hα hG hG' s (F := fun x => x)
    continuous_id growth_id
  set M := ∫ ω, G' ω s ∂Q with hM
  obtain ⟨an, -, la⟩ := score_limit_at Frac.fractionLimits hα hG hG' s (F := fun x => |x - M|)
    (by fun_prop) (growth_dist M)
  rw [(h' v S' Q G' hG' s).2.1]
  refine tendsto_of_tendsto_of_dist la (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_iff_dist_tendsto_zero.1 lm))
  have dn : Integrable (fun ω => |G n ω s - ∫ ω', G n ω' s ∂P n|) (P n) :=
    ((mn n).sub (integrable_const _)).abs
  rw [(h n v (S n) (P n) (G n) (hG n) s).2.1, Real.dist_eq, Real.dist_eq]
  beta_reduce
  rw [← integral_sub (an n) dn]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |(|G n ω s - M| - |G n ω s - ∫ ω', G n ω' s ∂P n|)| ∂P n
      ≤ ∫ _ω, |(∫ ω', G n ω' s ∂P n) - M| ∂P n := by
        refine integral_mono ((an n).sub dn).abs
          (integrable_const _) fun ω => ?_
        refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
        congr 1; ring
    _ = _ := by simp

theorem ageGapPassage : AgeGapPassage.{u} := by
  intro R θ c C hc hC hp g D V hg hs v hv A t hA hAt
  obtain ⟨α, -, -, -, -, -, hpos, hα, -⟩ := scores_near.{u}
  obtain ⟨f, hf, cf⟩ := Frac.fractionLimits.{u}.2
  obtain rfl := speed_unique hg (hf 0)
  choose Dn Vn hn using fun n => scoreSpread_exists.{u} (α n)
  have lD := dev_limit hα hn hs t v
  have A0 : 0 < A := by linarith
  have L0 : 0 < Real.log (2 + A) := Real.log_pos (by linarith)
  have D0 : 0 ≤ D t v := (spreadSupply.{u}.2.choose_spec.2 0 D V hs).1 t v |>.1
  have b0 : 0 < C * A ^ θ * (1 + D t v) := by positivity
  have lb : Tendsto (fun n => C * A ^ θ * (1 + Dn n t v)) atTop (𝓝 (C * A ^ θ * (1 + D t v))) :=
    (lD.const_add 1).const_mul _
  have lh : Tendsto (fun n => c / (C * A ^ θ * (1 + Dn n t v) * Real.log (2 + A) ^ 8)) atTop
      (𝓝 (c / (C * A ^ θ * (1 + D t v) * Real.log (2 + A) ^ 8))) :=
    tendsto_const_nhds.div (lb.mul_const _) (by positivity)
  have lg {x : ℕ → ℝ} {y : ℝ} (hx : Tendsto x atTop (𝓝 y)) :
      Tendsto (fun n => f (α n) (x n)) atTop (𝓝 (f 0 y)) :=
    (cf.tendsto ((0 : unitInterval), y)).comp (hα.prodMk_nhds hx)
  exact le_of_tendsto_of_tendsto'
    (((((lg (lh.const_add v)).add (lg (lh.const_sub v))).div_const 2).sub
      (lg tendsto_const_nhds)).const_mul A) lb
    fun n => hp (α n) (hpos n) (f (α n)) (Dn n) (Vn n) (hf _) (hn n) v hv A t hA hAt

end TetrominoDeposition.Mix.PowerVelocity
