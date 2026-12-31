/-
Le Chen. The two small first moments and the common cutoff. Book L:rc-apart, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Apart.Target
public import TetrominoDeposition.Ring.ConditionalReturn.Target
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Separation

open Graphical

variable {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]

lemma small {f : S → ℝ} {a : ℝ} (ha : 0 < a) (hn : ∀ ξ, 0 ≤ f ξ)
    (hf : Integrable f Q) (hmean : 10 * (∫ ξ, f ξ ∂Q) ≤ a) :
    9/10 ≤ Q.real {ξ | f ξ ≤ a} := by
  let E := {ξ | f ξ ≤ a}
  have m : NullMeasurableSet E Q := hf.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
  have bound : a * Q.real Eᶜ ≤ ∫ ξ, f ξ ∂Q := by
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) ha.le).trans
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hf a)
    intro ξ h
    change ¬ f ξ ≤ a at h
    exact (lt_of_not_ge h).le
  rw [probReal_compl_eq_one_sub₀ m] at bound
  change 9/10 ≤ Q.real E
  apply le_of_mul_le_mul_left _ ha
  linarith only [hmean,bound]

lemma return_prob {f : S → ℝ} {m K A b C : ℝ}
    (hA : 0 < A) (hb : b^2 ≤ A^2) (hC : 0 < C) (hK : 10*C ≤ K)
    (hf : MemLp (fun ξ => max (m - f ξ) 0) 1 Q)
    (hmean : lpNorm (fun ξ => max (m - f ξ) 0) 1 Q ≤ C*b) :
    9/10 ≤ Q.real {ξ | m - K*A ≤ f ξ} := by
  let D := fun ξ => max (m - f ξ) 0
  have hn (ξ) : 0 ≤ D ξ := le_max_right _ _
  have hi : (∫ ξ, D ξ ∂Q) ≤ C*b := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm D).trans ?_
    rwa [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  have hp : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hba : b ≤ A := le_of_sq_le_sq hb hA.le
  have hm : 10*(∫ ξ, D ξ ∂Q) ≤ K*A := by
    linarith only [hi,mul_le_mul_of_nonneg_left hba hC.le,mul_le_mul_of_nonneg_right hK hA.le]
  refine (small (mul_pos hp hA) hn (hf.integrable le_rfl) hm).trans (measureReal_mono ?_)
  intro ξ h
  exact sub_le_comm.mp ((le_max_left (m - f ξ) 0).trans h)

end TetrominoDeposition.Ring.Separation
