/-
Le Chen. Uniform absorption of the weighted contact bound. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PairedContactsCosts
public import TetrominoDeposition.Cell.FixedCountAbsorb

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements Competition

universe u

namespace PairedBound

/-- At fixed t the end estimate applies everywhere above t. Monotonicity
gives a finite starting coefficient below t. Only the number of iterations
depends on t, and the argument also works when the scale T vanishes. -/
lemma absorb {A D c β γ L H₀ : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c)
    (hγ : 0 < γ) (hg : γ < β) (hL : 1 ≤ L) (hH₀ : 1 ≤ H₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : ℝ → ℝ≥0∞) (T t : ℝ), 0 ≤ T → 1 ≤ t → Monotone F →
      (∀ x, t ≤ x → F x ≤ ENNReal.ofReal (L*T * Real.exp (L * x^γ))) →
      (∀ x, H₀ ≤ x → F x ≤ ENNReal.ofReal (L*T * Real.exp (L * x^γ)) +
        FixedCount.tail F A D c β x) →
      ∀ x, 1 ≤ x → F x ≤ ENNReal.ofReal (C*T * Real.exp (C * x^γ)) := by
  obtain ⟨U, hu⟩ := FixedCount.tail_cutoff hA hD hc (hγ.trans hg) hg L
  let H := max U H₀
  have hh : 1 ≤ H := hH₀.trans (le_max_right _ _)
  let C := max (2*L+1) (L * H^γ)
  have hC : 2*L + 1 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, fun F T t hT ht hm hend hr => ?_⟩
  let bound := fun K : ℝ => ∀ x, H ≤ x →
    F x ≤ ENNReal.ofReal (K*T * Real.exp (L * x^γ))
  have step : ∀ K, 0 ≤ K → bound K → bound (L + K/2) := by
    intro K hK ih x hx
    have hx1 := hh.trans hx
    have e : 1 ≤ Real.exp (L * x^γ) := Real.one_le_exp_iff.mpr (by positivity)
    have hs := hu F x (K*T) ((le_max_left U H₀).trans hx) (by positivity)
      (fun y hy => ih y (hx.trans hy))
    refine (hr x ((le_max_right U H₀).trans hx)).trans ?_
    refine (add_le_add le_rfl hs).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ K*T) e]
  have reduce : ∀ m : ℕ, bound (2*L + 2^m) → bound (2*L + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hb
      apply ih
      convert step _ (by positivity) hb using 1
      rw [pow_succ]
      ring
  obtain ⟨m, hm'⟩ := pow_unbounded_of_one_lt (L * Real.exp (L * t^γ))
    (by norm_num : (1:ℝ) < 2)
  have uniform : bound (2*L + 1) := by
    apply reduce m
    intro x hx
    have hx1 := hh.trans hx
    have e : 1 ≤ Real.exp (L * x^γ) := Real.one_le_exp_iff.mpr (by positivity)
    rcases le_total t x with h | h
    · refine (hend x h).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [show (0:ℝ) ≤ 2^m by positivity]) hT) (Real.exp_nonneg _)
    · refine (hm h).trans ((hend t le_rfl).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [mul_right_comm L T]
      exact (mul_le_mul_of_nonneg_right (show L * Real.exp (L * t^γ) ≤ 2*L + 2^m
        by linarith) hT).trans (le_mul_of_one_le_right (by positivity) e)
  intro x hx
  refine (hm (le_max_left x H)).trans ((uniform _ (le_max_right x H)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul (mul_le_mul_of_nonneg_right hC hT) _ (Real.exp_nonneg _)
    (mul_nonneg (by linarith) hT)
  apply Real.exp_le_exp.mpr
  rcases le_total H x with h | h
  · rw [max_eq_left h]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [max_eq_right h]
    exact (show L * H^γ ≤ C from le_max_right _ _).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hx hγ.le))

end PairedBound

end TetrominoDeposition.Cell
