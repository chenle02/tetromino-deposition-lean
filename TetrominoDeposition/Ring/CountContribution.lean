/-
Le Chen. Variance rate of the conditional mean from the count fluctuations. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.CountCondition

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Z : Ω → Stream L} {N : Time → Ω → ℕ} {γ σ₂ C : ℝ}

lemma poisson_linear_rate (L : ℕ) (γ : ℝ)
    (hm : ∀ t, Measurable (N t)) (hl : ∀ t, HasLaw (N t) (poissonMeasure (L*t)) P) :
    Tendsto (fun t : Time => variance (fun ω => γ * (N t ω : ℝ)) P / (t:ℝ))
      atTop (𝓝 ((L:ℝ)*γ^2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:Time)] with t ht
  have ht' : 0 < (t:ℝ) := ht
  rw [variance_const_mul,poisson_variance (hm t) (hl t),NNReal.coe_mul,NNReal.coe_natCast]
  field_simp

lemma conditional_mean_rate (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (hc : CountRate P Z γ σ₂ C)
    (hn : ∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧ HasLaw (N t) (poissonMeasure (L*t)) P) :
    Tendsto (fun t : Time => variance
      (P[clockColumn Z (N t) | MeasurableSpace.comap (N t) inferInstance]) P / (t:ℝ))
      atTop (𝓝 ((L:ℝ)*γ^2)) := by
  let F (t : Time) := P[clockColumn Z (N t) | MeasurableSpace.comap (N t) inferInstance]
  let G (t : Time) (ω : Ω) := γ * (N t ω : ℝ)
  have hv (t : Time) := clockColumn_l2 ha h (hn t).1 (hn t).2.1 (hn t).2.2
  have hf (t : Time) : MemLp (F t) 2 P := (hv t).condExp one_le_two
  have hg (t : Time) : MemLp (G t) 2 P := (poisson_memLp (hn t).1 (hn t).2.2).const_mul _
  have ht : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine variance_transfer (B := C^2) ht ?_ hf hg
    (poisson_linear_rate L γ (fun t => (hn t).1) (fun t => (hn t).2.2)) (by positivity)
  intro t
  refine (integral_mono_ae ((hf t).sub (hg t)).integrable_sq
    (integrable_const (C^2)) ?_).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  filter_upwards [clockColumn_condExp ha h (hn t).1 (hn t).2.1 (hv t)] with ω he
  change (F t ω - G t ω)^2 ≤ C^2
  dsimp only [F,G]
  rw [he,mul_comm γ,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc.1 (N t ω)).2 _

end TetrominoDeposition.Ring
