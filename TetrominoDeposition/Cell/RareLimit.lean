/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.RareEvent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D Y : Ω → ℝ} {S : Set Ω} {c k r : ℝ}

lemma rare_limit {S : ℝ → Set Ω} {V : ℝ → Ω → ℝ} (k : ℝ)
    (hs : ∀ r : ℝ, 0 < r → P.real (S r) ≤ (k*r)^2)
    (hi : Integrable D P) (hv : ∀ r, Integrable (V r) P)
    (hb : ∀ᶠ r in 𝓝[>] 0, ∀ᵐ ω ∂P, V r ω ^ 2 ≤ D ω) :
    Tendsto (fun r => (∫ ω in S r, V r ω ∂P) / r) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := (k^2+1)/ε
  have hc : 0 < c := by unfold c; positivity
  have eq : c*ε = k^2+1 := div_mul_cancel₀ _ hε.ne'
  have hh := hi.tendsto_setIntegral_nhds_zero (rare_mass_zero k hs)
  have hm : Tendsto (fun r => c^2 * ∫ ω in S r, D ω ∂P) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hh.const_mul (c^2)
  filter_upwards [hb,hm.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with r h hr hp
  have he := scale_integral (hv r) hi h (hs r hp) (measure_ne_top P _) hc hp
  rw [Real.dist_eq,sub_zero]
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith [sq_nonneg k]

end TetrominoDeposition.Cell
