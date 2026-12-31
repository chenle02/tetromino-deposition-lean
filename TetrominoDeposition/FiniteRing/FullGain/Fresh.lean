/-
Le Chen. L:full-gain. A new trial is independent of any observable of the previous profile.
Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.FullGain.Hit
public import TetrominoDeposition.Ring.StationaryStep

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.FiniteRing.Gain

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Stream L} {p : Shape}

omit [IsProbabilityMeasure μ] in
lemma shapes (hs : OnlyShape μ p) (hz : IID P (letterLaw L μ) Z) :
    ∀ᵐ ω ∂P, ∀ n, (Z ω n).2.1 = p := by
  refine ae_all_iff.mpr fun n => ?_
  refine ((hz.2.2 n).ae_iff (p := fun a => a.2.1 = p)
    (measurable_of_countable _)).mpr (ae_iff_of_countable.mpr ?_)
  rintro ⟨x,g⟩ hg
  apply hs g
  intro h
  exact hg (by rw [letterLaw, ← singleton_prod_singleton, Measure.prod_prod, h, mul_zero])

lemma fresh (ha : Admissible L μ) (hs : OnlyShape μ p)
    (hz : IID P (letterLaw L μ) Z) (n : ℕ) (F : Surface L → ℝ) :
    (∫ ω, ({a : Letter L | ¬ Hit a}.indicator (fun _ => (1:ℝ)) (Z ω n)) *
      F (height (Z ω) n) ∂P) =
      (1 - (Landing.width (p,false) : ℝ) / L) * ∫ ω, F (height (Z ω) n) ∂P := by
  let J := {a : Letter L | ¬ Hit a}.indicator (fun _ => (1:ℝ))
  have hm : Measurable (fun ω => J (Z ω n)) := (measurable_of_countable J).comp hz.1.eval
  have hi : IndepFun (fun ω => J (Z ω n)) (fun ω => F (height (Z ω) n)) P := by
    simp_rw [height, prefix_list]
    exact (hz.strip n).symm.comp
      ((measurable_of_countable J).comp (measurable_pi_apply 0))
      (measurable_of_countable (fun u : Fin n → Letter L => F (run (List.ofFn u) 0)))
  have he : (∫ ω, J (Z ω n) ∂P) = 1 - (Landing.width (p,false) : ℝ) / L := by
    refine ((hz.2.2 n).integral_comp (measurable_of_countable J).aestronglyMeasurable).trans ?_
    unfold J
    rw [integral_indicator_const _ (Set.to_countable _).measurableSet,
      smul_eq_mul, mul_one, miss_prob ha hs]
  exact (hi.integral_fun_mul_eq_mul_integral hm.aestronglyMeasurable
    (prefix_integrable hz n F).aestronglyMeasurable).trans (congrArg (· * _) he)

end TetrominoDeposition.FiniteRing.Gain
