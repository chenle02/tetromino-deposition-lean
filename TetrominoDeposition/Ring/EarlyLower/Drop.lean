/-
Le Chen. A one-sided drop on an event gives a variance lower bound. Book L:rc-early, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Moments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma variance_of_drop {X : Ω → ℝ} (hx : MemLp X 2 P) {E : Set Ω} (me : MeasurableSet E)
    {p d : ℝ} (hp : p ≤ P.real E) (hd : 0 ≤ d)
    (he : ∀ ω ∈ E, X ω + d ≤ ∫ ξ, X ξ ∂P) :
    p*d^2 ≤ variance X P := by
  let f := fun ω => (X ω - ∫ ξ, X ξ ∂P)^2
  have hf : Integrable f P := (hx.sub (memLp_const _)).integrable_sq
  rw [variance_eq_integral hx.aemeasurable]
  refine (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans ?_
  have eq : P.real E * d^2 = ∫ _ω in E, d^2 ∂P := by rw [setIntegral_const,smul_eq_mul]
  rw [eq]
  refine (setIntegral_mono_on (integrable_const _).integrableOn hf.integrableOn me ?_).trans
    (setIntegral_le_integral hf (.of_forall fun ω => sq_nonneg _))
  intro ω hω
  have bound : d ≤ (∫ ξ, X ξ ∂P) - X ω := by linarith only [he ω hω]
  exact (pow_le_pow_left₀ hd bound 2).trans_eq (sub_sq_comm _ _)

end TetrominoDeposition.Ring.Early
