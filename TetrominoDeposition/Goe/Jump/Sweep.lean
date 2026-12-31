/-
Le Chen. The probabilities that the maximum of H + U is nearly reached on the cell number k
have a bounded sum over k, up to the factor L. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Tilted

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {S : Type} [MeasurableSpace S] {Q : Measure S} {B : S → ℝ → ℝ}
  [IsProbabilityMeasure Q]

/-- The path nearly reaches its maximum over E at the site x. -/
def near (E : Set ℝ) (U : ℝ → ℝ) (Δ x : ℝ) : Set (ℝ → ℝ) :=
  {H | ∀ y ∈ E, H y + U y ≤ H x + U x + 4 * Δ}

/-- After the hat of height 5 Δ the maximum over the sites in Y is at x, except for sites near
the cell [p, q]. -/
def wins (Y : Set ℝ) (U : ℝ → ℝ) (Δ p q x : ℝ) : Set (ℝ → ℝ) :=
  {H | ∀ y ∈ Y, y ∉ Icc (p - Δ ^ 2) (q + Δ ^ 2) → H y + U y ≤ H x + U x - Δ}

lemma wins_meas {Y : Set ℝ} (hY : Y.Countable) (U : ℝ → ℝ) (Δ p q x : ℝ) :
    MeasurableSet (wins Y U Δ p q x) := by
  have e : wins Y U Δ p q x = ⋂ y ∈ Y, {H | y ∉ Icc (p - Δ ^ 2) (q + Δ ^ 2) →
      H y + U y ≤ H x + U x - Δ} := by
    ext H; simp [wins]
  rw [e]
  refine .biInter hY fun y _ => ?_
  by_cases h : y ∈ Icc (p - Δ ^ 2) (q + Δ ^ 2)
  · simp [h]
  · simp only [h, not_false_eq_true, true_imp_iff]
    exact measurableSet_le ((measurable_pi_apply y).add_const _)
      (((measurable_pi_apply x).add_const _).sub_const _)

/-- One cell: the hat makes the near maximum a true one. -/
theorem near_wins (hB : TwoSidedMotion Q B) {E Y : Set ℝ} (hY : Y.Countable) (sub : Y ⊆ E)
    {U : ℝ → ℝ} {Δ p q x L : ℝ} (hΔ : 0 < Δ) (hx : x ∈ Icc p q) (hL : 0 < L) (N : ℕ) :
    Q.real {σ | B σ ∈ near E U Δ x} ≤ L * Q.real {σ | B σ ∈ wins Y U Δ p q x} +
      Real.exp (N * (N + 1) / 2 * 128) / L ^ N := by
  have d0 : 0 ≤ Δ ^ 2 := by positivity
  refine hat_bound hB (p := p) (q := q) (d := Δ ^ 2) (s := 5 / (2 * Δ)) d0 ?_ hL N
    (wins_meas hY U Δ p q x) fun σ h y hy hn => ?_
  · have : (5 / (2 * Δ)) ^ 2 * Δ ^ 2 = 25 / 4 := by field_simp; norm_num
    rw [this]; norm_num
  · have hy' := h y (sub hy)
    have out : hat p q (Δ ^ 2) (5 / (2 * Δ)) y = 0 := by
      rcases le_or_gt (p - Δ ^ 2) y with h1 | h1
      · refine hat_right d0 (hx.1.trans hx.2) ?_
        by_contra hc
        exact hn ⟨h1, (not_le.1 hc).le⟩
      · exact hat_left d0 (hx.1.trans hx.2) h1.le
    have inn : hat p q (Δ ^ 2) (5 / (2 * Δ)) x = 5 * Δ := by
      rw [hat_mid d0 hx.1 hx.2]
      field_simp
    simp only [out, inn]
    linarith

/-- A set of indices whose members are pairwise within R has at most R + 1 members. -/
lemma card_near {n : ℕ} (s : Finset (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → ((j : ℕ) : ℝ) - (i : ℕ) ≤ R) : (s.card : ℝ) ≤ R + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  let a := s.min' hs
  let b := s.max' hs
  have ab : a ≤ b := s.min'_le_max' hs
  have c : s.card ≤ (b : ℕ) + 1 - a := by
    have : s ⊆ Finset.Icc a b := fun i hi => Finset.mem_Icc.2 ⟨s.min'_le i hi, s.le_max' i hi⟩
    refine (Finset.card_le_card this).trans (le_of_eq ?_)
    exact Fin.card_Icc a b
  have ab' : (a : ℕ) ≤ b := ab
  have c' : (s.card : ℝ) ≤ (b : ℕ) + 1 - (a : ℕ) := by
    have : s.card + a ≤ (b : ℕ) + 1 := by omega
    have : ((s.card + a : ℕ) : ℝ) ≤ ((b : ℕ) + 1 : ℕ) := by exact_mod_cast this
    push_cast at this
    linarith
  linarith [h a (s.min'_mem hs) b (s.max'_mem hs) ab]

/-- **The sum over the cells.** The cell number k is [z k - 4 w, z k + 6 w] with z k = z₀ + k w,
and x k is a site of E in the cell. -/
theorem sweep (hB : TwoSidedMotion Q B) {E : Set ℝ} {U : ℝ → ℝ} {Δ w L z₀ : ℝ} (hΔ : 0 < Δ)
    (hw : 0 < w) (hL : 0 < L) (N n : ℕ) (I : Finset (Fin n)) (x : Fin n → ℝ)
    (hx : ∀ k ∈ I, x k ∈ E ∧ x k ∈ Icc (z₀ + (k : ℕ) * w - 4 * w) (z₀ + (k : ℕ) * w + 6 * w)) :
    ∑ k ∈ I, Q.real {σ | B σ ∈ near E U Δ (x k)} ≤ L * (11 + Δ ^ 2 / w) +
      n * (Real.exp (N * (N + 1) / 2 * 128) / L ^ N) := by
  classical
  let Y : Set ℝ := x '' I
  have hY : Y.Countable := (I.finite_toSet.image x).countable
  have sub : Y ⊆ E := by
    rintro _ ⟨k, hk, rfl⟩
    exact (hx k hk).1
  let c (k : Fin n) : ℝ := z₀ + (k : ℕ) * w
  let A (k : Fin n) : Set S := {σ | B σ ∈ wins Y U Δ (c k - 4 * w) (c k + 6 * w) (x k)}
  have mA (k) : MeasurableSet (A k) := hB.measurable (wins_meas hY U Δ _ _ _)
  have one (k) (hk : k ∈ I) := near_wins hB hY sub (U := U) hΔ (hx k hk).2 hL N
  have count (σ : S) : ∑ k ∈ I, (A k).indicator (fun _ => (1 : ℝ)) σ ≤ 11 + Δ ^ 2 / w := by
    have e : ∑ k ∈ I, (A k).indicator (fun _ => (1 : ℝ)) σ =
        ((I.filter fun k => σ ∈ A k).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      exact Finset.sum_congr rfl fun k _ => by simp [indicator_apply]
    rw [e]
    have q0 : 0 ≤ Δ ^ 2 / w := by positivity
    refine (card_near _ (R := 10 + Δ ^ 2 / w) (by positivity) fun i hi j hj hij => ?_).trans
      (by linarith)
    obtain ⟨i1, i2⟩ := Finset.mem_filter.1 hi
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    by_contra hc
    have far : 10 * w + Δ ^ 2 < c j - c i := by
      have h1 := mul_lt_mul_of_pos_right (not_le.1 hc) hw
      have h2 : (10 + Δ ^ 2 / w) * w = 10 * w + Δ ^ 2 := by field_simp
      have h3 : (((j : ℕ) : ℝ) - (i : ℕ)) * w = c j - c i := by simp only [c]; ring
      linarith
    have d0 : 0 ≤ Δ ^ 2 := by positivity
    have xi := (hx i i1).2
    have xj := (hx j j1).2
    have h1 := i2 (x j) ⟨j, j1, rfl⟩ fun h => by
      have := h.2; have := xj.1
      simp only [c] at *
      linarith
    have h2 := j2 (x i) ⟨i, i1, rfl⟩ fun h => by
      have := h.1; have := xi.2
      simp only [c] at *
      linarith
    linarith
  have int (k : Fin n) : Integrable ((A k).indicator fun _ => (1 : ℝ)) Q :=
    (integrable_const 1).indicator (mA k)
  have tot : ∑ k ∈ I, Q.real (A k) ≤ 11 + Δ ^ 2 / w := by
    have e (k : Fin n) : Q.real (A k) = ∫ σ, (A k).indicator (fun _ => (1 : ℝ)) σ ∂Q := by
      rw [integral_indicator_const _ (mA k), smul_eq_mul, mul_one]
    simp only [e]
    rw [← integral_finsetSum _ fun k _ => int k]
    refine (integral_mono (integrable_finsetSum _ fun k _ => int k) (integrable_const _)
      count).trans (by simp)
  have c0 : 0 ≤ Real.exp (N * (N + 1) / 2 * 128) / L ^ N := by positivity
  calc ∑ k ∈ I, Q.real {σ | B σ ∈ near E U Δ (x k)}
      ≤ ∑ k ∈ I, (L * Q.real (A k) + Real.exp (N * (N + 1) / 2 * 128) / L ^ N) :=
        Finset.sum_le_sum one
    _ = L * ∑ k ∈ I, Q.real (A k) + I.card * (Real.exp (N * (N + 1) / 2 * 128) / L ^ N) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        have : (I.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ I).trans (by simp)
        gcongr

end TetrominoDeposition.Goe.Jump
