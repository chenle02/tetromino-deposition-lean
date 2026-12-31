/-
Le Chen. The first success among attempts 1, 2, 4, …, 2ⁿ. Book, Chapter 15: first success at j
> 1 requires failure at j/2. No independence of the attempts is needed.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.Chernoff
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace TetrominoDeposition.Cell.TwoProfiles

/-- e^{-x} ≤ 2/x² for x > 0. -/
lemma exp_neg_le_sq {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 2 / x ^ 2 := by
  have h := pow_div_factorial_le_exp x hx.le 2
  norm_num [Nat.factorial] at h
  rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos x) (by positivity)]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The pointwise choice. A contains the last attempt's success; the chosen
attempt succeeds on A; its size is paid for by the earlier failures. -/
lemma first_success_choice {S : ℕ → Set Ω} (hS : ∀ k, MeasurableSet (S k)) (n : ℕ) :
    ∃ (A : Set Ω) (k : Ω → ℕ), MeasurableSet A ∧ Measurable k ∧ S n ⊆ A ∧
      (∀ ω, k ω ≤ n) ∧ (∀ ω ∈ A, ω ∈ S (k ω)) ∧
      ∀ ω, (2:ℝ) ^ k ω ≤ 1 + ∑ i ∈ Finset.range n,
        (S i)ᶜ.indicator (fun _ => (2:ℝ) ^ (i+1)) ω := by
  classical
  induction n with
  | zero =>
    exact ⟨S 0, fun _ => 0, hS 0, measurable_const, subset_rfl, fun _ => le_rfl,
      fun _ h => h, fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨A, k, hA, hk, hn, hle, hs, hb⟩ := ih
    refine ⟨A ∪ S (n+1), A.piecewise k (fun _ => n+1), hA.union (hS _),
      hk.piecewise hA measurable_const, Set.subset_union_right, ?_, ?_, ?_⟩
    · intro ω
      by_cases h : ω ∈ A
      · simpa [h] using (hle ω).trans (Nat.le_succ n)
      · simp [h]
    · intro ω hω
      by_cases h : ω ∈ A
      · simpa [h] using hs ω h
      · simpa [h] using hω.resolve_left h
    · intro ω
      rw [Finset.sum_range_succ]
      by_cases h : ω ∈ A
      · have h0 : 0 ≤ (S n)ᶜ.indicator (fun _ => (2:ℝ) ^ (n+1)) ω :=
          Set.indicator_nonneg (fun _ _ => by positivity) _
        simp only [h, Set.piecewise_eq_of_mem]
        linarith [hb ω]
      · have hc : ω ∈ (S n)ᶜ := fun h' => h (hn h')
        have h0 : 0 ≤ ∑ i ∈ Finset.range n, (S i)ᶜ.indicator (fun _ => (2:ℝ) ^ (i+1)) ω :=
          Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _
        simp only [h, not_false_eq_true, Set.piecewise_eq_of_notMem, Set.indicator_of_mem hc]
        linarith

/-- If attempt 2ᵏ fails with probability at most C e^{-κ 2ᵏ}, the search up to
2ⁿ fails with probability at most C e^{-κ 2ⁿ}, and the mean size of the chosen
attempt is bounded by a constant free of n. -/
theorem first_success {S : ℕ → Set Ω} (hS : ∀ k, MeasurableSet (S k)) {C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ) (n : ℕ)
    (hf : ∀ k ≤ n, P.real (S k)ᶜ ≤ C * exp (-(κ * 2 ^ k))) :
    ∃ (A : Set Ω) (k : Ω → ℕ), MeasurableSet A ∧ Measurable k ∧
      (∀ ω, k ω ≤ n) ∧ (∀ ω ∈ A, ω ∈ S (k ω)) ∧
      P.real Aᶜ ≤ C * exp (-(κ * 2 ^ n)) ∧
      Integrable (fun ω => (2:ℝ) ^ k ω) P ∧
      (∫ ω, (2:ℝ) ^ k ω ∂P) ≤ 1 + 8 * C / κ ^ 2 := by
  obtain ⟨A, k, hA, hk, hn, hle, hs, hb⟩ := first_success_choice hS n
  have hi : ∀ i, Integrable ((S i)ᶜ.indicator (fun _ => (2:ℝ) ^ (i+1))) P := fun i =>
    (integrable_const _).indicator (hS i).compl
  have hR : Integrable (fun ω => 1 + ∑ i ∈ Finset.range n,
      (S i)ᶜ.indicator (fun _ => (2:ℝ) ^ (i+1)) ω) P :=
    (integrable_const 1).add (integrable_finsetSum _ fun i _ => hi i)
  have hkm : Measurable (fun ω => (2:ℝ) ^ k ω) :=
    (measurable_of_countable fun m : ℕ => (2:ℝ) ^ m).comp hk
  have hki : Integrable (fun ω => (2:ℝ) ^ k ω) P := by
    refine hR.mono' hkm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb ω
  refine ⟨A, k, hA, hk, hle, hs,
    (measureReal_mono (Set.compl_subset_compl.mpr hn)).trans (hf n le_rfl), hki, ?_⟩
  have h1 := integral_mono hki hR hb
  have hsum : Integrable (fun ω => ∑ i ∈ Finset.range n,
      (S i)ᶜ.indicator (fun _ => (2:ℝ) ^ (i+1)) ω) P := integrable_finsetSum _ fun i _ => hi i
  rw [integral_add (integrable_const 1) hsum, integral_finsetSum _ fun i _ => hi i,
    integral_const, probReal_univ, one_smul] at h1
  have h2 : ∀ i ∈ Finset.range n, (∫ ω, (S i)ᶜ.indicator (fun _ => (2:ℝ) ^ (i+1)) ω ∂P) ≤
      4 * C / κ ^ 2 * (1 / 2) ^ i := by
    intro i hin
    rw [integral_indicator (hS i).compl, setIntegral_const, smul_eq_mul]
    have hp : (0:ℝ) < 2 ^ i := by positivity
    have h3 := hf i (Finset.mem_range.mp hin).le
    have h4 := exp_neg_le_sq (mul_pos hκ hp)
    calc P.real (S i)ᶜ * 2 ^ (i+1) ≤ (C * (2 / (κ * 2 ^ i) ^ 2)) * 2 ^ (i+1) := by
          gcongr
          exact h3.trans (by gcongr)
      _ = 4 * C / κ ^ 2 * (1 / 2) ^ i := by
          rw [one_div, inv_pow, pow_succ]; field_simp; ring
  have h5 : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le n
  have h6 : 0 ≤ 4 * C / κ ^ 2 := by positivity
  calc (∫ ω, (2:ℝ) ^ k ω ∂P) ≤ 1 + ∑ i ∈ Finset.range n, 4 * C / κ ^ 2 * (1 / 2) ^ i :=
        h1.trans (by gcongr with i hin; exact h2 i hin)
    _ ≤ 1 + 4 * C / κ ^ 2 * 2 := by rw [← Finset.mul_sum]; gcongr
    _ = 1 + 8 * C / κ ^ 2 := by ring

end TetrominoDeposition.Cell.TwoProfiles
