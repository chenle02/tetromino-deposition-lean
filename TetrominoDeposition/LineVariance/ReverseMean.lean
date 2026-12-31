/-
Le Chen. Mean insertion at every rank. Average finite ring words with
the prefix on the inside, keeping the suffix in chronological order.
-/
module

public import TetrominoDeposition.LineVariance.ReverseInsertionTarget
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

variable (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ]

namespace ReverseWord

/-- A canonical stream supplies the block laws for the finite word averages. -/
lemma iid : IID (Measure.infinitePi fun _ : ℕ => letterLaw L μ) (letterLaw L μ) id :=
  ⟨measurable_id, iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id),
    fun k => (measurePreserving_eval_infinitePi (fun _ : ℕ => letterLaw L μ) k).hasLaw⟩

lemma split (j k : ℕ) (f : List (Letter L) → ℝ) :
    avg L μ (j + k) f = avg L μ k (fun v => avg L μ j (fun u => f (u ++ v))) := by
  rw [avg_add (iid L μ)]
  exact integral_integral_swap (f := fun u v => f (List.ofFn u ++ List.ofFn v))
    Integrable.of_finite

lemma empty (f : List (Letter L) → ℝ) : avg L μ 0 f = f [] := by
  simp [avg]

lemma sub (k : ℕ) (f g : List (Letter L) → ℝ) :
    avg L μ k (fun v => f v - g v) = avg L μ k f - avg L μ k g :=
  integral_sub Integrable.of_finite Integrable.of_finite

/-- Reveal one more letter immediately to the left of the known suffix. -/
lemma cons (k : ℕ) (f : List (Letter L) → ℝ) :
    avg L μ (k + 1) f = avg L μ k (fun v => ∫ a, f (a :: v) ∂letterLaw L μ) := by
  rw [Nat.add_comm k 1, split L μ 1 k]
  simp_rw [avg_one (iid L μ)]
  rfl

/-- Conditional mean of the terminal height given the suffix v. -/
def heightMean (j : ℕ) (v : List (Letter L)) : ℝ :=
  avg L μ j (fun u => run (u ++ v) 0 0)

lemma heightMean_succ (j : ℕ) (v : List (Letter L)) :
    heightMean L μ (j + 1) v =
      ∫ a, heightMean L μ j (a :: v) ∂letterLaw L μ := by
  unfold heightMean
  rw [split L μ j 1, avg_one (iid L μ)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

lemma avg_heightMean (j k : ℕ) :
    avg L μ k (heightMean L μ j) = expectedHeight L μ (j + k) :=
  (split L μ j k (fun w => run w 0 0)).symm

lemma gain_eq (j : ℕ) (v : List (Letter L)) (a : Letter L) :
    insertionGain L μ j v a = heightMean L μ j (a :: v) - heightMean L μ j v :=
  sub L μ j (fun u => run (u ++ (a :: v)) 0 0) (fun u => run (u ++ v) 0 0)

lemma gain_mean (j : ℕ) (v : List (Letter L)) :
    (∫ a, insertionGain L μ j v a ∂letterLaw L μ) =
      heightMean L μ (j + 1) v - heightMean L μ j v := by
  simp_rw [gain_eq L μ]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, ← heightMean_succ]
  simp

end ReverseWord

open ReverseWord

/-- The unconditional gain depends only on the length before insertion. -/
theorem mean_insertionGain (j k : ℕ) :
    avg L μ k (fun v => ∫ a, insertionGain L μ j v a ∂letterLaw L μ) =
      expectedHeight L μ (j + k + 1) - expectedHeight L μ (j + k) := by
  simp_rw [gain_mean]
  rw [ReverseWord.sub L μ k (heightMean L μ (j + 1)) (heightMean L μ j),
    avg_heightMean, avg_heightMean, Nat.add_right_comm j 1 k]

end TetrominoDeposition.LineVariance
