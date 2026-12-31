/-
Le Chen. From the two spatial moments in L² to the squared width in L¹. Book, Chapter 6,
T:width-limit.
-/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Basic
public import TetrominoDeposition.Ring.Spatial
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

private lemma mean_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (h : MemLp X 2 P) (a : ℝ) :
    (∫ ω, |X ω - a| ∂P) ≤ Real.sqrt (mse P X a) := by
  have hz : MemLp (fun ω => |X ω - a|) 2 P := (h.sub (memLp_const a)).abs
  have hv := variance_nonneg (fun ω => |X ω - a|) P
  rw [variance_eq_sub hz] at hv
  change 0 ≤ (∫ ω, |X ω - a| ^ 2 ∂P) - (∫ ω, |X ω - a| ∂P) ^ 2 at hv
  simp only [sq_abs] at hv
  unfold mse
  exact (Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)).mpr (sub_nonneg.mp hv)

private lemma error_bound (x y a b : ℝ) :
    |(y - x^2) - (b - a^2)| ≤ |y - b| + ((x - a)^2 + 2 * |a| * |x - a|) := by
  rw [show (y - x^2) - (b - a^2) = (y - b) - ((x - a)^2 + 2 * a * (x - a)) by ring]
  refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]

private lemma split_width {L : ℕ} [NeZero L] (h : Surface L) :
    widthSq h = avg 2 h - (avg 1 h)^2 := by
  simpa only [avg, pow_one] using widthSq_eq h

lemma conclude {L : ℕ → ℕ} [∀ i, NeZero (L i)] {S : ℕ → Type*}
    [∀ i, MeasurableSpace (S i)] (Q : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (Q i)] (H : ∀ i, S i → Surface (L i)) (m : ℕ → ℝ)
    (hi : ∀ (q i : ℕ), MemLp (fun ω => avg q (H i ω)) 2 (Q i))
    (ht : ∀ q : ℕ, Tendsto (fun i => mse (Q i) (fun ω => avg q (H i ω)) (m q)) atTop (𝓝 0)) :
    WidthL1 Q (fun i ω => widthSq (H i ω)) (m 2 - (m 1)^2) := by
  have hw (i : ℕ) : Integrable (fun ω => widthSq (H i ω)) (Q i) := by
    simp_rw [split_width]
    exact ((hi 2 i).integrable one_le_two).sub' (hi 1 i).integrable_sq
  let E (q i : ℕ) := mse (Q i) (fun ω => avg q (H i ω)) (m q)
  have hu : Tendsto (fun i => Real.sqrt (E 2 i) +
      (E 1 i + 2 * |m 1| * Real.sqrt (E 1 i))) atTop (𝓝 0) := by
    simpa only [E, Real.sqrt_zero, mul_zero, add_zero] using
      (ht 2).sqrt.add ((ht 1).add ((ht 1).sqrt.const_mul (2 * |m 1|)))
  refine ⟨hw, squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_) hu⟩
  have ha (q : ℕ) : Integrable (fun ω => |avg q (H i ω) - m q|) (Q i) :=
    (((hi q i).integrable one_le_two).sub' (integrable_const (m q))).abs
  have hs : Integrable (fun ω => (avg 1 (H i ω) - m 1)^2) (Q i) :=
    ((hi 1 i).sub (memLp_const (m 1))).integrable_sq
  have hc := (ha 1).const_mul (2 * |m 1|)
  have he := ((hw i).sub' (integrable_const (m 2 - (m 1)^2))).abs
  refine (integral_mono he ((ha 2).add (hs.add hc)) (fun ω => ?_)).trans ?_
  · simp only [Pi.add_apply, split_width]
    exact error_bound _ _ _ _
  · rw [integral_add' (ha 2) (hs.add hc), integral_add' hs hc, integral_const_mul]
    exact add_le_add (mean_abs_le (hi 2 i) _) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mean_abs_le (hi 1 i) _) (by positivity)))

end TetrominoDeposition.FiniteRing.Limit
