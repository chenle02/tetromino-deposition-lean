/-
Le Chen. L:jar-variance, T:line-variance. Sum the price gains and then the separations
for E:every-jar.
-/
module

public import TetrominoDeposition.LineVariance.LineLowerBound.Cutoff
public import TetrominoDeposition.LineVariance.LineLowerBound.Bounds

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.LineVariance.LineLowerBound

open Graphical EveryJar

universe u

lemma failure_threshold {F t : ℝ} (hf : 0 < F) (ht : 2 + 4*F ≤ t) :
    F / t^2 ≤ 1/4 := by
  have ht' : 0 < t := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The application of C14 to C13 is internal to this implication.
The constants from meeting and the good-list estimate precede the
choice of jar, sample space and time. -/
theorem varianceFromPrices : VarianceFromPrices.{u} := by
  intro model meeting prices single lower
  obtain ⟨C,hC,miss⟩ := meeting
  obtain ⟨K,ε,hK,hε,hε',hnum⟩ := meeting_constants hC
  obtain ⟨c,F,D,hc,hF,_,bounds⟩ := single
  let t₀ := 2 + 4*F
  have h0 : 2 ≤ t₀ := by unfold t₀; linarith
  refine ⟨constant c ε t₀,constant_pos hc hε (by linarith),?_⟩
  intro μ _ Ω _ P _ N B h t
  obtain ⟨param,_,inputs⟩ := model.2 μ
  obtain ⟨_,hm,hp⟩ := inputs Ω P N B h
  have hκ : logPower μ = 1 ∨ logPower μ = 2 := by
    unfold logPower
    split <;> simp
  have hv : 0 ≤ lineVariance P N B t := variance_nonneg _ _
  rw [mul_assoc]
  refine all_times hc hε h0 param.least.1.1.le param.le_one hκ t.coe_nonneg hv
    (lower μ Ω P N B h t) ?_
  intro ht
  have ht' := h0.trans ht
  have htT : 2 ≤ t := by exact_mod_cast ht'
  obtain ⟨m,_,pay⟩ := bounds t htT
  obtain ⟨_,bad,gain⟩ := pay μ Ω P N B h
  have small := bad.trans (failure_threshold hF ht)
  have hl := Real.log_pos (show 1 < 2 + (t:ℝ) by linarith)
  have hr : 0 ≤ c * leastMass μ / Real.log (2 + (t:ℝ)) ^ logPower μ :=
    div_nonneg (mul_nonneg hc.le param.least.1.1.le) (pow_nonneg hl.le _)
  exact large_time prices (hm t) (hp t) (by linarith) hC hK hε hε' hnum
    (miss μ Ω P N B h t ht') hr small gain

end TetrominoDeposition.LineVariance.LineLowerBound
