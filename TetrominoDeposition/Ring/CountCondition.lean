/-
Le Chen. Conditional mean and variance of the height given the number of launches. Book,
Chapter 7.
-/
module

public import TetrominoDeposition.Ring.RateClosure
public import TetrominoDeposition.Ring.MixCondition
public import TetrominoDeposition.Ring.PoissonMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Z : Ω → Stream L} {N : Ω → ℕ}

def clockColumn (Z : Ω → Stream L) (N : Ω → ℕ) (ω : Ω) := originColumn Z (N ω) ω

lemma clockColumn_l2 (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (hm : Measurable N) (hi : IndepFun N Z P) {r : Time}
    (hn : HasLaw N (poissonMeasure r) P) :
    MemLp (clockColumn Z N) 2 P :=
  (statistics_height (wordDynamics ha.1) ha h hm hi (poisson_memLp hm hn)).2.2.1 0

lemma origin_meas (n : ℕ) : Measurable (fun z : Stream L => height z n 0) :=
  (measurable_pi_apply 0).comp ((height_meas L).comp (measurable_const.prodMk measurable_id))

lemma clockColumn_condExp (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (hm : Measurable N) (hi : IndepFun N Z P) (hf : MemLp (clockColumn Z N) 2 P) :
    P[clockColumn Z N | MeasurableSpace.comap N inferInstance] =ᵐ[P]
      fun ω => ∫ w, originColumn Z (N ω) w ∂P :=
  mix_condition (f := fun n z => height z n 0) hm h.1 hi origin_meas
    (hf.integrable one_le_two) (fun n => (height_columns ha h n 0).integrable one_le_two)

lemma clockColumn_condVar (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (hm : Measurable N) (hi : IndepFun N Z P) (hf : MemLp (clockColumn Z N) 2 P) :
    condVar (MeasurableSpace.comap N inferInstance) (clockColumn Z N) P =ᵐ[P]
      fun ω => variance (originColumn Z (N ω)) P := by
  have e₂ : P[clockColumn Z N ^ 2 | MeasurableSpace.comap N inferInstance] =ᵐ[P]
      fun ω => ∫ w, (originColumn Z (N ω) w)^2 ∂P :=
    mix_condition (f := fun n z => (height z n 0)^2) hm h.1 hi
      (fun n => (origin_meas n).pow_const _) hf.integrable_sq
      (fun n => (height_columns ha h n 0).integrable_sq)
  refine (condVar_ae_eq_condExp_sq_sub_sq_condExp hm.comap_le hf).trans ?_
  filter_upwards [e₂,clockColumn_condExp ha h hm hi hf] with ω h₂ h₁
  have hc : MemLp (originColumn Z (N ω)) 2 P := height_columns ha h _ _
  rw [Pi.sub_apply,Pi.pow_apply,variance_eq_sub hc,h₂,h₁]
  rfl

end TetrominoDeposition.Ring
