/-
Le Chen. Absorbing a dyadic sum at larger allowances. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedCountDepth

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

/-- The tail appearing in the two redraw estimates. -/
def tail (F : ℝ → ℝ≥0∞) (A D c β h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
    ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * β))) * F (D * 2^l) else 0)

private lemma small_term {A D c β γ : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c)
    (hβ : 0 < β) (hg : γ < β) (B : ℝ) :
    ∃ H : ℝ, ∀ l : ℕ, H ≤ D * 2^l →
      A * (Real.exp (-c * (2:ℝ)^((l:ℝ) * β)) * Real.exp (B * (D * 2^l)^γ)) ≤
        1/4 * (1/2:ℝ)^l := by
  obtain ⟨L, hL, h⟩ := series_bound hc hβ hg B hD.le
  refine ⟨D * (4*A*L), fun l hl => ?_⟩
  have ht : 4*A*L ≤ (4:ℝ)^l :=
    (le_of_mul_le_mul_left hl hD).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have h8 : (0:ℝ) < 8^l := by positivity
  apply le_of_mul_le_mul_left _ h8
  rw [mul_left_comm ((8:ℝ)^l) A, mul_left_comm ((8:ℝ)^l) (1/4), ← mul_pow,
    show (8:ℝ) * (1/2) = 4 by norm_num]
  exact (mul_le_mul_of_nonneg_left (h l) hA.le).trans (by linarith)

/-- The cutoff depends on B, but is independent of the current prefactor K. -/
lemma tail_cutoff {A D c β γ : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c)
    (hβ : 0 < β) (hg : γ < β) (B : ℝ) :
    ∃ H : ℝ, ∀ (F : ℝ → ℝ≥0∞) (h K : ℝ), H ≤ h → 0 ≤ K →
      (∀ x, h ≤ x → F x ≤ ENNReal.ofReal (K * Real.exp (B * x^γ))) →
      tail F A D c β h ≤ ENNReal.ofReal (K/2) := by
  obtain ⟨H, hH⟩ := small_term hA hD hc hβ hg B
  refine ⟨H, fun F h K hh hK hF => ?_⟩
  unfold tail
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (b := ∑' l : ℕ, ENNReal.ofReal (K/4) * ENNReal.ofReal ((1/2:ℝ)^l)) ?_ ?_
  · refine tsum_le_tsum fun l => ?_
    split
    · next hl =>
      refine le_trans (mul_le_mul_right (mul_le_mul_right (hF _ hl) _) _) ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hA.le,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have g := mul_le_mul_of_nonneg_left (hH l (hh.trans hl)) hK
      linarith
    · simp
  · rw [ENNReal.tsum_mul_left, sum_halves, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Iterating the halving step from any finite initial bound replaces the supremum argument. Only
the number of steps uses the initial bound. The resulting estimate is independent of it. -/
lemma absorb {A D c β γ B H₀ : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c)
    (hγ : 0 < γ) (hg : γ < β) (hB : 0 < B) (hH₀ : 1 ≤ H₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : ℝ → ℝ≥0∞) (ok : ℝ → Prop), Monotone F →
      (∀ {x y}, 1 ≤ x → x ≤ y → ok x → ok y) →
      (∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ x, F x ≤ K) →
      (∀ x, H₀ ≤ x → ok x →
        F x ≤ ENNReal.ofReal (B * Real.exp (B * x^γ)) + tail F A D c β x) →
      ∀ x, 1 ≤ x → ok x → F x ≤ ENNReal.ofReal (C * Real.exp (C * x^γ)) := by
  obtain ⟨T, ht⟩ := tail_cutoff hA hD hc (hγ.trans hg) hg B
  let H := max T H₀
  have hh : 1 ≤ H := hH₀.trans (le_max_right _ _)
  let C := max (2*B+1) (B * H^γ)
  have hC : 2*B + 1 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, fun F ok hm ho hf hr => ?_⟩
  obtain ⟨K, hk, hcap⟩ := hf
  let bound := fun L : ℝ => ∀ x, H ≤ x → ok x →
    F x ≤ ENNReal.ofReal (L * Real.exp (B * x^γ))
  have step : ∀ L, 0 ≤ L → bound L → bound (B + L/2) := by
    intro L hL ih x hx ox
    have hx1 := hh.trans hx
    have e : 1 ≤ Real.exp (B * x^γ) := Real.one_le_exp_iff.mpr (by positivity)
    have hs := ht F x L ((le_max_left T H₀).trans hx) hL
      (fun y hy => ih y (hx.trans hy) (ho hx1 hy ox))
    refine (hr x ((le_max_right T H₀).trans hx) ox).trans ?_
    refine (add_le_add le_rfl hs).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have reduce : ∀ m : ℕ, bound (2*B + 2^m) → bound (2*B + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hb
      apply ih
      convert step _ (by positivity) hb using 1
      rw [pow_succ]
      ring
  obtain ⟨m, hm'⟩ := pow_unbounded_of_one_lt K.toReal (by norm_num : (1:ℝ) < 2)
  have hu : bound (2*B + 1) := by
    apply reduce m
    intro x hx _
    have hx1 := hh.trans hx
    have e : 1 ≤ Real.exp (B * x^γ) := Real.one_le_exp_iff.mpr (by positivity)
    refine (hcap x).trans ((ENNReal.le_ofReal_iff_toReal_le hk (by positivity)).mpr ?_)
    exact (show K.toReal ≤ 2*B + 2^m by linarith).trans
      (le_mul_of_one_le_right (by positivity) e)
  intro x hx ox
  have mx := le_max_left x H
  refine (hm mx).trans ((hu _ (le_max_right x H) (ho hx mx ox)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul hC _ (Real.exp_nonneg _) (by linarith)
  apply Real.exp_le_exp.mpr
  rcases le_total H x with h | h
  · rw [max_eq_left h]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [max_eq_right h]
    exact (show B * H^γ ≤ C from le_max_right _ _).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hx hγ.le))

end FixedCount

end TetrominoDeposition.Cell
