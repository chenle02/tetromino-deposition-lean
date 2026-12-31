/-
Le Chen. Summing the cost of all reachable sites on a failure event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FailureSitesReach
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

/-- Take a square root of each probability. The cubic bound then pays for
the site weight and the summable inverse square. -/
private lemma failure_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (E : Set Ω) {R : Set Ω} {x B : ℝ}
    (h : |x|^3 * Real.sqrt (P.real R) ≤ B) :
    |x| * P.real (E ∩ R) ≤ 1/x^2 * (B*Real.sqrt (P.real E)) := by
  by_cases hx : x = 0
  · simp [hx]
  have hi : P.real (E ∩ R) ≤ Real.sqrt (P.real R) * Real.sqrt (P.real E) := by
    rw [← Real.sqrt_mul measureReal_nonneg]
    refine (Real.sqrt_sq measureReal_nonneg).symm.le.trans (Real.sqrt_le_sqrt ?_)
    rw [sq]
    exact mul_le_mul (measureReal_mono inter_subset_right (measure_ne_top _ _))
      (measureReal_mono inter_subset_left (measure_ne_top _ _)) measureReal_nonneg measureReal_nonneg
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (sq_pos_of_ne_zero hx),← sq_abs]
  calc
    _ = |x|^3 * P.real (E ∩ R) := by ring
    _ ≤ |x|^3 * (Real.sqrt (P.real R) * Real.sqrt (P.real E)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

lemma failure_sites {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {T z u : ℝ},
      LineInput.{v} → X.KernelInput → X.ScoreBounds a c C → 1 ≤ T → 0 ≤ z →
        ∀ (E : Set Ω) (y : ℤ),
          let b := fun x : ℤ => |(x:ℝ)| * X.law.real (E ∩ {ω | ∃ q, X.HasScore z T u x y ω q})
          Summable b ∧ ∑' x, b x ≤ L*(1+T+|(y:ℝ)|)^3*Real.sqrt (X.law.real E) := by
  obtain ⟨K,hK,hb⟩ := failure_reach.{v} hc hC a
  let f := fun x : ℤ => 1 / (x:ℝ)^2
  have hf : Summable f := Real.summable_one_div_int_pow.mpr (by decide)
  have hf' : 0 < ∑' x, f x :=
    hf.tsum_pos (fun _ => one_div_nonneg.mpr (sq_nonneg _)) 1 (by norm_num [f])
  refine ⟨(∑' x, f x)*K,mul_pos hf' hK,?_⟩
  intro Ω _ X T z u _ hk hs hT hz E y b
  let A := K*(1+T+|(y:ℝ)|)^3*Real.sqrt (X.law.real E)
  have hh (x : ℤ) : b x ≤ f x * A :=
    failure_inter E (hb (u := u) hk hs (zero_le_one.trans hT) hz x y)
  have hsum : Summable b := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (abs_nonneg _) measureReal_nonneg) hh (hf.mul_right A)
  refine ⟨hsum,(hsum.tsum_le_tsum hh (hf.mul_right A)).trans_eq ?_⟩
  rw [tsum_mul_right]
  unfold A
  ring

end TetrominoDeposition.Ages.Diagram
