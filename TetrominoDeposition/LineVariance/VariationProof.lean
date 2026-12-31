/-
B1 for T:line-variance (b). Fixed-count comparison under the product law of the ring letters.
Book, Chapter 8.
-/
module

public import TetrominoDeposition.LineVariance.VariationLaunch
import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L]

private lemma variation_diff (h k : Surface L) :
    |cyclicVar h - cyclicVar k| ≤ cyclicVar (h-k) := by
  unfold cyclicVar
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm (h (x+1)) (k (x+1)) (h x) (k x)]
  exact abs_abs_sub_abs_le _ _

/-- The older surface sees u first. Only the common suffix v must fit
for this deterministic comparison. -/
private lemma common_suffix (u v : List (Letter L)) (hv : Fits v) :
    |cyclicVar (run (u ++ v) 0) - cyclicVar (run v 0)| ≤ cyclicVar (run u 0) := by
  rw [run_append]
  have bound := word_contraction hv (run u 0) 0
  rw [sub_zero] at bound
  exact (variation_diff _ _).trans bound

variable {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℕ → Letter L}

private lemma avg_const (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ]
    (n : ℕ) (c : ℝ) : avg L μ n (fun _ => c) = c := by
  rw [avg, integral_const, probReal_univ, one_smul]

private lemma avg_change (ha : Admissible L μ) (hz : IID P (letterLaw L μ) Z)
    (n : ℕ) (F G B : List (Letter L) → ℝ) (h : ∀ w, Fits w → |F w - G w| ≤ B w) :
    |avg L μ n F - avg L μ n G| ≤ avg L μ n B := by
  unfold avg
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  exact abs_integral_le_integral_abs.trans
    (avg_mono ha hz (m := n) (f := fun w => |F w - G w|) (g := B) h)

/-- First average the j shared letters for each fixed prefix, then
average the k earlier letters. The two counts can independently be zero. -/
private lemma two_counts (ha : Admissible L μ) (hz : IID P (letterLaw L μ) Z)
    (j k : ℕ) :
    let V := fun u : List (Letter L) => cyclicVar (run u 0)
    |avg L μ (j+k) V - avg L μ j V| ≤ avg L μ k V := by
  intro V
  have inner (u : List (Letter L)) :
      |avg L μ j (fun v => V (u ++ v)) - avg L μ j V| ≤ V u := by
    exact (avg_change ha hz j (fun v => V (u ++ v)) V (fun _ => V u)
      (common_suffix u)).trans_eq (avg_const L μ j (V u))
  rw [Nat.add_comm j k, avg_add hz]
  have outer := avg_change ha hz k (fun u => avg L μ j (fun v => V (u ++ v)))
    (fun _ => avg L μ j V) V (fun u _ => inner u)
  rwa [avg_const] at outer

variable [IsProbabilityMeasure P]

/-- Rotation preserves the joint law of both ends of a bond. -/
private lemma avg_edge (ha : Admissible L μ) (hz : IID P (letterLaw L μ) Z)
    (n : ℕ) (x : ZMod L) :
    avg L μ n (fun u => |run u 0 (x+1) - run u 0 x|) = countSlope L μ n := by
  have hr := (statistics_fixed (wordDynamics ha.1) ha hz n).2.1 x
  have hm : Measurable (fun H : Surface L => |H 1 - H 0|) :=
    continuous_abs.measurable.comp ((measurable_pi_apply 1).sub (measurable_pi_apply 0))
  have hd : IdentDistrib (fun ω => |height (Z ω) n (x+1) - height (Z ω) n x|)
      (fun ω => |height (Z ω) n 1 - height (Z ω) n 0|) P P := by
    simpa only [comp_def, rotate, zero_add, add_comm 1 x] using hr.comp hm
  exact (prefix_integral hz n (fun h => |h (x+1) - h x|)).symm.trans
    (hd.integral_eq.trans (prefix_integral hz n (fun h => |h 1 - h 0|)))

private lemma avg_variation (ha : Admissible L μ) (hz : IID P (letterLaw L μ) Z)
    (n : ℕ) :
    avg L μ n (fun u => cyclicVar (run u 0)) = (L : ℝ) * countSlope L μ n := by
  unfold avg cyclicVar
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  trans ∑ _x : ZMod L, countSlope L μ n
  · exact Finset.sum_congr rfl fun x _ => avg_edge ha hz n x
  · rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Fixed-count E:slope-ages, with no auxiliary probability space
in the statement. -/
lemma countSlope_change (ha : Admissible L μ) (j k : ℕ) :
    |countSlope L μ (j+k) - countSlope L μ j| ≤ countSlope L μ k := by
  let Q := Measure.infinitePi fun _ : ℕ => letterLaw L μ
  have hz : IID Q (letterLaw L μ) id :=
    ⟨measurable_id, iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id),
      fun i => (eval_preserving (letterLaw L μ) i).hasLaw⟩
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have bound := two_counts ha hz j k
  dsimp only at bound
  rw [avg_variation ha hz, avg_variation ha hz, avg_variation ha hz,
    ← mul_sub, abs_mul, abs_of_pos hL] at bound
  exact (mul_le_mul_iff_right₀ hL).mp bound

/-- B1. -/
theorem countVariation : CountVariation := by
  intro L inst
  exact ⟨fun _ _ ha => launch_contraction ha, fun _ _ ha => countSlope_change ha⟩

end TetrominoDeposition.LineVariance
