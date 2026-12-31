/- Le Chen. T:independence. Counting the positions deleted from a finite word. -/
module

public import TetrominoDeposition.Later.Basic.Independence.Words
public import TetrominoDeposition.Ring.WordAverage
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal
namespace TetrominoDeposition.Later.Basic.Columns

open Graphical _root_.TetrominoDeposition.Ring

open scoped Classical

/-- Split the binomial sum according to the fate of the last letter. -/
lemma binomial_step (q : ℝ) (n : ℕ) (b : ℕ → ℝ) :
    (∑ i ∈ Finset.range (n+1+1), ((n+1).choose i : ℝ) * q^(n+1-i) * b i) =
    q * (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * q^(n-i) * b i) +
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * q^(n-i) * b (i+1) := by
  let F (i : ℕ) := (n.choose i : ℝ) * q^(n-i) * b i
  let G (i : ℕ) := (n.choose i : ℝ) * q^(n-i) * b (i+1)
  let H (i : ℕ) := ((n+1).choose i : ℝ) * q^(n+1-i) * b i
  have h0 : H 0 = q * F 0 := by simp [H,F,pow_succ]; ring
  have h1 (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      H (i+1) = q * F (i+1) + G i := by
    have hi' := Finset.mem_range.mp hi
    dsimp only [H,F,G]
    rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
    by_cases h : n < i+1
    · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
      ring
    · rw [show n - i = n - (i+1) + 1 by omega, pow_succ]
      ring
  have hs : (∑ i ∈ Finset.range (n+1), F (i+1)) + F 0 =
      ∑ i ∈ Finset.range (n+1), F i := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ F (n+1)]
    simp [F]
  change (∑ i ∈ Finset.range (n+1+1), H i) =
    q * (∑ i ∈ Finset.range (n+1), F i) + ∑ i ∈ Finset.range (n+1), G i
  rw [Finset.sum_range_succ' H, h0, Finset.sum_congr rfl h1,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← hs]
  ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → ℕ → Letter L}

def restrictWord (D : Set (Letter L)) (f : List (Letter L) → ℝ) (w : List (Letter L)) :=
  if clear D w then f w else 0

def keepStep (μ : Measure Mark) (D : Set (Letter L)) (f : List (Letter L) → ℝ)
    (u : List (Letter L)) :=
  ∫ a, if a ∈ D then 0 else f (u ++ [a]) ∂letterLaw L μ

lemma avg_snoc (h : IID P (letterLaw L μ) Z) (n : ℕ) (f : List (Letter L) → ℝ) :
    avg L μ (n+1) f = avg L μ n (fun w => ∫ a, f (w ++ [a]) ∂letterLaw L μ) := by
  rw [avg_add h]
  simp_rw [avg_one h]

lemma restrict_step (h : IID P (letterLaw L μ) Z) (D : Set (Letter L)) (n : ℕ)
    (f : List (Letter L) → ℝ) :
    avg L μ (n+1) (restrictWord D f) = avg L μ n (restrictWord D (keepStep μ D f)) := by
  rw [avg_snoc h]
  apply congrArg (avg L μ n)
  funext w
  by_cases hw : clear D w
  · simp only [restrictWord, clear_snoc, hw, true_and, ite_true, keepStep, ite_not]
  · simp [restrictWord, clear_snoc, hw]

lemma trim_step (h : IID P (letterLaw L μ) Z) (D : Set (Letter L)) (n : ℕ)
    (f : List (Letter L) → ℝ) :
    avg L μ (n+1) (f ∘ trim D) = (letterLaw L μ).real D * avg L μ n (f ∘ trim D) +
      avg L μ n (keepStep μ D f ∘ trim D) := by
  have step (w : List (Letter L)) :
      (∫ a, (f ∘ trim D) (w ++ [a]) ∂letterLaw L μ) =
      (letterLaw L μ).real D * f (trim D w) + keepStep μ D f (trim D w) := by
    have e : (fun a => (f ∘ trim D) (w ++ [a])) =
        fun a => D.indicator (fun _ => f (trim D w)) a +
          (if a ∈ D then 0 else f (trim D w ++ [a])) := by
      funext a
      by_cases ha : a ∈ D <;> simp [trim_snoc, ha]
    rw [e, integral_add Integrable.of_finite Integrable.of_finite,
      integral_indicator_const _ (Set.toFinite D).measurableSet, smul_eq_mul]
    rfl
  rw [avg_snoc h]
  simp_rw [step]
  unfold avg
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
  rfl

/-- Given an original length n, sum over the number i of retained letters.
The i-letter average already carries the probability of avoiding D. -/
lemma trim_avg (h : IID P (letterLaw L μ) Z) (D : Set (Letter L)) (n : ℕ)
    (f : List (Letter L) → ℝ) :
    avg L μ n (f ∘ trim D) = ∑ i ∈ Finset.range (n+1),
      (n.choose i : ℝ) * (letterLaw L μ).real D ^ (n-i) * avg L μ i (restrictWord D f) := by
  induction n generalizing f with
  | zero => simp [avg, trim, restrictWord, clear]
  | succ n ih =>
    rw [trim_step h, ih, ih, binomial_step _ n (fun i => avg L μ i (restrictWord D f))]
    simp_rw [restrict_step h]

end TetrominoDeposition.Later.Basic.Columns
