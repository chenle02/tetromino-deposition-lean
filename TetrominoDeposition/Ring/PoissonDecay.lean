/-
Le Chen. Averaging the convergence factor at a Poisson count. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.BlockDecay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

lemma pgf (r : Time) {q : ℝ} (hq : 0 ≤ q) :
    (∫ n : ℕ, q^n ∂poissonMeasure r) = Real.exp (r * (q-1)) := by
  let s : Time := r * ⟨q,hq⟩
  have he : (s : ℝ) = (r : ℝ) * q := rfl
  have hs := (hasSum_one_poissonMeasure s).mul_left (Real.exp (r * (q-1)))
  rw [integral_poissonMeasure]
  rw [mul_one] at hs
  refine HasSum.tsum_eq (hs.congr_fun fun n => ?_)
  symm
  change Real.exp ((r:ℝ) * (q-1)) * (Real.exp (-(s : ℝ)) * (s : ℝ)^n / n.factorial) =
    (Real.exp (-(r : ℝ)) * (r : ℝ)^n / n.factorial) * q^n
  rw [he,mul_pow,← mul_div_assoc,← mul_assoc,← Real.exp_add,
    show (r:ℝ) * (q-1) + -(r*q) = -(r:ℝ) by ring]
  ring

lemma bounded_sequence {P : Measure ℕ} [IsProbabilityMeasure P] {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) : Integrable f P := by
  refine (integrable_const (1:ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable ?_
  exact Eventually.of_forall fun n => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf n).1]
    exact (hf n).2

lemma blockError_mean (L : ℕ) [NeZero L] {ρ : ℝ} (hp : 0 < ρ) (hu : ρ ≤ 1/2)
    (t : Time) :
    (∫ n, blockError L ρ n ∂poissonMeasure (L*t)) ≤ 2 * Real.exp (-ρ*t/4) := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  let q := 1 - ρ/(4*(L:ℝ))
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hq1 : q ≤ 1 := sub_le_self _ (by positivity)
  have hi : Integrable (fun n : ℕ => q ^ n) (poissonMeasure (L*t)) :=
    bounded_sequence fun n => ⟨pow_nonneg hq _,pow_le_one₀ hq hq1⟩
  have hb := bounded_sequence (P := poissonMeasure (L*t))
    (blockError_bounds L hp.le (show ρ ≤ 1 by linarith))
  refine (integral_mono hb (hi.const_mul 2) (blockError_le_pow L hp hu)).trans_eq ?_
  rw [integral_const_mul,pgf _ hq,NNReal.coe_mul,NNReal.coe_natCast]
  congr 2
  dsimp [q]
  have hn : (L : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end TetrominoDeposition.Ring
