/-
Le Chen. Reverse conditional variance at a fixed launch count.
The increment of the second moment of the conditional mean is the
suffix average of the variance over the newly revealed letter.
-/
module

public import TetrominoDeposition.LineVariance.ReverseMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

variable (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ]

namespace ReverseWord

lemma finite_variance {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) :
    variance f P = (∫ x, (f x)^2 ∂P) - (∫ x, f x ∂P)^2 :=
  variance_eq_sub ((memLp_two_iff_integrable_sq
    (measurable_of_countable f).aestronglyMeasurable).mpr Integrable.of_finite)

/-- At fixed suffix the omitted-word mean is constant in the new letter. -/
lemma gain_variance (j : ℕ) (v : List (Letter L)) :
    variance (insertionGain L μ j v) (letterLaw L μ) =
      (∫ a, (heightMean L μ j (a :: v))^2 ∂letterLaw L μ) -
        (heightMean L μ (j + 1) v)^2 := by
  rw [show insertionGain L μ j v = fun a =>
    heightMean L μ j (a :: v) - heightMean L μ j v from funext (gain_eq L μ j v)]
  rw [variance_sub_const (measurable_of_countable
    (fun a => heightMean L μ j (a :: v))).aestronglyMeasurable,
    finite_variance, heightMean_succ]

/-- Second moment after revealing k letters, with j still unknown. -/
def energy (j k : ℕ) : ℝ := avg L μ k (fun v => (heightMean L μ j v)^2)

lemma step (j k : ℕ) :
    avg L μ k (fun v => variance (insertionGain L μ j v) (letterLaw L μ)) =
      energy L μ j (k + 1) - energy L μ (j + 1) k := by
  unfold energy
  rw [cons]
  simp_rw [gain_variance]
  exact sub L μ k (fun v => ∫ a, (heightMean L μ j (a :: v))^2 ∂letterLaw L μ)
    (fun v => (heightMean L μ (j + 1) v)^2)

/-- No letters known gives the square of the mean. All letters known
gives the second moment of the terminal height, including at n = 0. -/
lemma endpoints (n : ℕ) :
    countVariance L μ n = energy L μ 0 n - energy L μ n 0 := by
  have hz (v : List (Letter L)) : heightMean L μ 0 v = run v 0 0 := by
    rw [heightMean, empty, List.nil_append]
  have hn : heightMean L μ n [] = expectedHeight L μ n := by
    simpa only [empty, Nat.add_zero] using avg_heightMean L μ n 0
  unfold countVariance energy
  rw [finite_variance, empty, hn]
  simp_rw [hz]
  rfl

end ReverseWord

open ReverseWord

theorem countVariance_eq_sum (n : ℕ) :
    countVariance L μ n =
      ∑ k ∈ Finset.range n, avg L μ k (fun v =>
        variance (insertionGain L μ (n - 1 - k) v) (letterLaw L μ)) := by
  let E := fun k => energy L μ (n - k) k
  calc
    countVariance L μ n = E n - E 0 := by simp only [E, Nat.sub_self, Nat.sub_zero, endpoints]
    _ = ∑ k ∈ Finset.range n, (E (k + 1) - E k) := (Finset.sum_range_sub E n).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have : k < n := Finset.mem_range.mp hk
      rw [step, show n - 1 - k + 1 = n - k by omega,
        show n - 1 - k = n - (k + 1) by omega]

/-- G1, both insertion identities for the same IID law. -/
theorem reverseInsertion : ReverseInsertion := by
  intro L _ _ μ _
  exact ⟨mean_insertionGain L μ, countVariance_eq_sum L μ⟩

end TetrominoDeposition.LineVariance
