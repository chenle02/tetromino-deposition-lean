/-
Le Chen. T:line-variance. From long initial averages to a bound at every fixed count, then
to the excess drift. Book, Chapter 12.
We adapt the comparison of growth with gaps between neighbouring columns in S. Chatterjee,
Existence of stationary ballistic deposition on the infinite lattice (2023).
-/
module

public import TetrominoDeposition.LineVariance.CountUpperTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.LineVariance.B4

open Graphical TetrominoDeposition.Ring

/-- A persistent gap above twice the average bound would cost a positive
amount at every shift k. The initial j terms can pay only a fixed amount. -/
lemma pointwise_of_sums (s : ℕ → ℝ) (C : ℝ) (hn : ∀ i, 0 ≤ s i)
    (hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, s i ≤ C * n)
    (j : ℕ) (hc : ∀ k, |s (j + k) - s j| ≤ s k) : s j ≤ 2 * C := by
  by_contra! h
  have hd : 0 < s j - 2 * C := sub_pos.mpr h
  obtain ⟨n, hn'⟩ := exists_nat_gt (C * j / (s j - 2 * C))
  have hcost := (div_lt_iff₀ hd).mp hn'
  have hj : 0 ≤ ∑ i ∈ Finset.range j, s i := Finset.sum_nonneg fun i _ => hn i
  have hshift := hs (j + n)
  rw [Finset.sum_range_add, Nat.cast_add] at hshift
  have hall : ∑ _k ∈ Finset.range n, s j ≤
      ∑ k ∈ Finset.range n, (s (j + k) + s k) := by
    refine Finset.sum_le_sum fun k _ => ?_
    linarith only [(abs_le.mp (hc k)).1]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at hall
  linarith only [hcost, hj, hshift, hall, hs n]

lemma slope (hv : CountVariation) (hs : SlopeSumBound) : PointwiseSlopeBound := by
  intro L _ hL μ _ hp j
  have hw : ∀ g : Mark, Landing.width g < 9 := by decide
  have ha : Admissible L μ := ⟨by omega, fun g _ => (hw g).trans_le hL⟩
  have hn (k : ℕ) : 0 ≤ countSlope L μ k := integral_nonneg fun _ => abs_nonneg _
  have hav (n : ℕ) : ∑ k ∈ Finset.range n, countSlope L μ k ≤
      68 / Real.sqrt (interactionMass μ) * n := by
    rw [div_mul_eq_mul_div]
    exact hs L hL μ hp n
  convert pointwise_of_sums _ _ hn hav j ((hv L).2 μ ha j) using 1
  ring

/-- The estimate also holds at zero mass since the width is then zero.
No bound on the slope itself is needed in that case. -/
lemma drift (hb : InsertionBounds) (hs : PointwiseSlopeBound) : ExcessDriftBound := by
  intro L _ hL μ _ j
  obtain ⟨hp, hp1, _, _, hw, hw4⟩ := hb.jar μ
  obtain ⟨lo, hi⟩ := hb.drift L hL μ j
  have hn : 0 ≤ countSlope L μ j := integral_nonneg fun _ => abs_nonneg _
  have hw0 := hp.trans hw
  refine ⟨le_trans (by positivity) lo, hi.trans ?_⟩
  rcases hp.eq_or_lt with he | hp'
  · have hW : interactionWidth μ = 0 := by linarith
    simp [hW, ← he]
  have hr := Real.sqrt_pos.mpr hp'
  have hr1 : Real.sqrt (interactionMass μ) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hp1
  calc
    _ ≤ (4 * interactionMass μ) * (4 + 5 * (136 / Real.sqrt (interactionMass μ)) / 2) := by
      have hu := hs L hL μ hp' j
      exact mul_le_mul hw4 (by linarith only [hu]) (by positivity) (by positivity)
    _ = 16 * interactionMass μ + 1360 * Real.sqrt (interactionMass μ) := by
      field_simp
      nlinarith only [Real.sq_sqrt hp]
    _ ≤ _ := by nlinarith only [Real.sq_sqrt hp, mul_le_mul_of_nonneg_left hr1 hr.le]

end TetrominoDeposition.LineVariance.B4
