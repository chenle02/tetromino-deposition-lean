/-
Le Chen. Multiplicity after returning to the original law. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedRecoveryTarget
public import TetrominoDeposition.Cell.FixedCountClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma sum_integrals_le (f : ℤ → Ω → ℝ≥0∞) :
    ∑' i, ∫⁻ w, f i w ∂μ ≤ ∫⁻ w, ∑' i, f i w ∂μ := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hf : ∑ i ∈ s, ∫⁻ w, f i w ∂μ ≤ ∫⁻ w, ∑ i ∈ s, f i w ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
  refine hf.trans (lintegral_mono fun w => ?_)
  rw [tsum_eq_iSup_sum]
  exact le_iSup (fun a : Finset ℤ => ∑ i ∈ a, f i w) s

open scoped Classical in
private lemma windows {U : Set ℤ} (hf : U.Finite) (d : ℕ) (v : ℝ≥0∞) :
    (∑' i : ℤ, if ∃ k ∈ U, |i - k| ≤ (d:ℤ) then v else 0) ≤
      U.ncard * (2*(d:ℝ≥0∞)+1) * v := by
  classical
  let I := fun k : ℤ => Finset.Icc (k-d) (k+d)
  let J := hf.toFinset.biUnion I
  have hm : ∀ i : ℤ, (∃ k ∈ U, |i - k| ≤ (d:ℤ)) ↔ i ∈ J := by
    intro i
    simp only [J, Finset.mem_biUnion, Finite.mem_toFinset, I, Finset.mem_Icc, abs_le]
    exact exists_congr fun k => and_congr_right fun _ => by omega
  have hi : ∀ k, (I k).card = 2*d+1 := by
    intro k
    unfold I
    rw [Int.card_Icc]
    omega
  have hj : J.card ≤ U.ncard * (2*d+1) := by
    refine Finset.card_biUnion_le.trans ?_
    simp [hi, ncard_eq_toFinset_card _ hf]
  simp only [hm]
  rw [tsum_eq_sum (s := J) (fun i h => ite_eq_right h),
    Finset.sum_congr rfl (g := fun _ => v) (fun i h => ite_eq_left h),
    Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast hj) _

/-- One common winner bounds the number of successful sites. -/
lemma winner_sum [IsProbabilityMeasure μ] (W : Ω → ℤ) (Z : Ω → ℕ) (d j : ℕ) :
    (∑' i : ℤ, charge μ {w | |i - W w| ≤ (d:ℤ)} Z d j) ≤
      ((2*(d:ℝ≥0∞)+1) * (1+d)^j) * (1 + ∫⁻ w, (Z w : ℝ≥0∞)^j ∂μ) := by
  unfold charge
  refine (sum_integrals_le _).trans ?_
  rw [show (1:ℝ≥0∞) + (∫⁻ w, (Z w:ℝ≥0∞)^j ∂μ) =
      ∫⁻ w, 1 + (Z w:ℝ≥0∞)^j ∂μ by rw [lintegral_add_left measurable_const]; simp,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun w => ?_
  have hw := windows (finite_singleton (W w)) d (((Z w:ℝ≥0∞)+d)^j)
  simp only [mem_singleton_iff, exists_eq_left, ncard_singleton, Nat.cast_one, one_mul] at hw
  simp only [indicator_apply, mem_ofPred_eq]
  refine hw.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  rcases Nat.eq_zero_or_pos (Z w) with hz | hz
  · rw [hz, Nat.cast_zero, zero_add]
    exact (pow_le_pow_left₀ (by positivity) (le_add_self : (d:ℝ≥0∞) ≤ 1+d) j).trans
      (le_mul_of_one_le_right (by positivity) le_self_add)
  · have hz' : (1:ℝ≥0∞) ≤ Z w := by exact_mod_cast hz
    have hh : (Z w:ℝ≥0∞)+d ≤ (1+d)*(Z w:ℝ≥0∞) := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hz')
    refine (pow_le_pow_left₀ (by positivity) hh j).trans ?_
    rw [mul_pow]
    exact mul_le_mul_right le_add_self _

/-- The exceptional site may move. Every enlarged witness is charged
at most 2d+1 times, even if the recovery windows overlap. -/
lemma window_sum (U : Ω → Set ℤ) (Z : Ω → ℕ) (d j : ℕ)
    (hu : ∀ᵐ w ∂μ, (U w).Finite) (hz : ∀ w, (U w).ncard = Z w) :
    (∑' i : ℤ, charge μ {w | ∃ k ∈ U w, |i - k| ≤ (d:ℤ)} Z d j) ≤
      ((2*(d:ℝ≥0∞)+1) * (1+d)^j) * ∫⁻ w, (Z w : ℝ≥0∞)^(j+1) ∂μ := by
  unfold charge
  refine (sum_integrals_le _).trans ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [hu] with w hw
  have hr := windows hw d (((Z w:ℝ≥0∞)+d)^j)
  rw [hz] at hr
  classical
  simp only [indicator_apply, mem_ofPred_eq]
  refine hr.trans ?_
  rcases Nat.eq_zero_or_pos (Z w) with e | e
  · simp [e]
  have he : (1:ℝ≥0∞) ≤ Z w := by exact_mod_cast e
  have hh : (Z w:ℝ≥0∞)+d ≤ (1+d)*(Z w:ℝ≥0∞) := by
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) he)
  refine (mul_le_mul_right (pow_le_pow_left₀ (by positivity) hh j) _).trans_eq ?_
  rw [mul_pow, pow_succ]
  ring

end FixedCount

end TetrominoDeposition.Cell
