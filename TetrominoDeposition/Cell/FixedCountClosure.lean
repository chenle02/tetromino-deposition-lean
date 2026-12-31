/-
Le Chen. The single-source moment induction from the redraw recursion. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedCountMeas
public import TetrominoDeposition.Cell.FixedCountAbsorb

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

/-- Absorb the polynomial loss and the preceding moment in one exponential. -/
lemma good_cost {A B C δ γ : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C)
    (hg : 0 < γ) (hd : δ ≤ γ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (x : ℝ) (v : ℝ≥0∞), 1 ≤ x →
      v ≤ ENNReal.ofReal (C * Real.exp (C * (B*x)^γ)) →
      ENNReal.ofReal (A * (1+x)^A * Real.exp (A * x^δ)) * (1+v) ≤
        ENNReal.ofReal (L * Real.exp (L * x^γ)) := by
  let L := max (A * (1+C)) (A * 2^γ / γ + A + C * B^γ)
  have hL : A * (1+C) ≤ L := le_max_left _ _
  refine ⟨L, lt_of_lt_of_le (by positivity) hL, fun x v hx hv => ?_⟩
  have hx0 : 0 < x := by linarith
  have he : 1 ≤ Real.exp (C * (B*x)^γ) := Real.one_le_exp_iff.mpr (by positivity)
  have hv' : 1 + v ≤ ENNReal.ofReal ((1+C) * Real.exp (C * (B*x)^γ)) := by
    rw [add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (by simpa using ENNReal.ofReal_le_ofReal he) hv
  refine (mul_le_mul_right hv' _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hl : Real.log (1+x) * A ≤ A * 2^γ / γ * x^γ := by
    have hx' := Real.rpow_le_rpow (by positivity : 0 ≤ 1+x) (by linarith : 1+x ≤ 2*x) hg.le
    rw [Real.mul_rpow (by norm_num) hx0.le] at hx'
    refine (mul_le_mul_of_nonneg_right ((Real.log_le_rpow_div (by positivity) hg).trans
      (div_le_div_of_nonneg_right hx' hg.le)) (by linarith : 0 ≤ A)).trans_eq ?_
    ring
  have hg' : Real.log (1+x) * A + A * x^δ + C * (B*x)^γ ≤ L * x^γ := by
    rw [Real.mul_rpow (by linarith : 0 ≤ B) hx0.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show A * 2^γ / γ + A + C * B^γ ≤ L from le_max_right _ _) (by positivity))
    linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hd)
      (by linarith : 0 ≤ A)]
  rw [Real.rpow_def_of_pos (show 0 < 1+x by positivity) A]
  refine le_trans ?_ (mul_le_mul hL (Real.exp_le_exp.mpr hg') (Real.exp_nonneg _) (by
    exact le_trans (by positivity) hL))
  rw [Real.exp_add, Real.exp_add]
  exact le_of_eq (by ring)

private def OrderBound (α : unitInterval) (P γ : ℝ) (j : ℕ) (C : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
    ∀ (t s : Time), s ≤ t → ∀ (y : ℤ) (x : ℝ), 1 ≤ x → (s : ℝ) ≤ 3 * x ^ P →
      moment μ N M t s y j x ≤ ENNReal.ofReal (C * Real.exp (C * x^γ))

end FixedCount

open FixedCount

theorem fixedCountFromRecursion : FixedCountFromRecursion.{u} := by
  intro α _ hr
  obtain ⟨l, ω, P₀, hl, h1, hw, hω, hp, recu⟩ := hr
  refine ⟨l/2, P₀, by linarith, by linarith, hp, fun P hP => ?_⟩
  let γ := 1 - l/2
  have hg : 0 < γ := by unfold γ; linarith
  have hP0 : 0 ≤ P := by linarith
  have all_orders : ∀ j, ∃ C, 1 ≤ C ∧ OrderBound.{u} α P γ j C := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, le_rfl, fun Ω _ μ _ N M _ t s _ y x hx _ => ?_⟩
      have he : 1 ≤ Real.exp (x^γ) := Real.one_le_exp_iff.mpr (by positivity)
      simpa [moment] using ENNReal.ofReal_le_ofReal he
    | succ j ih =>
      obtain ⟨C, hC, ih⟩ := ih
      obtain ⟨A, B, D, c, H, ha, hb, hd, hc, hh, step⟩ := recu P hP j
      obtain ⟨L, hL, good⟩ := good_cost ha hb hC hg
        (show 1-l ≤ γ by unfold γ; linarith)
      obtain ⟨U, hU, hu⟩ := absorb (by linarith : 0 < A) (by linarith : 0 < D) hc hg
        (show γ < 1-ω by unfold γ; linarith) hL hh
      refine ⟨U, hU, fun Ω _ μ _ N M hm t s hst y => ?_⟩
      let ok := fun x : ℝ => (s : ℝ) ≤ 3 * x^P
      have up : ∀ {x z : ℝ}, 1 ≤ x → x ≤ z → ok x → ok z :=
        fun hx hxz ho => le_trans ho (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (zero_le_one.trans hx) hxz hP0) (by norm_num))
      refine hu _ ok (moment_mono hm hst y (j+1)) up (moment_cap hm hst y (j+1)) ?_
      intro x hx ho
      have hx1 := hh.trans hx
      have bx := le_mul_of_one_le_left (zero_le_one.trans hx1) hb
      exact (step Ω μ N M hm t s hst y x hx ho).trans (add_le_add
        (good x _ hx1 (ih Ω μ N M hm t s hst y _ (hx1.trans bx) (up hx1 bx ho))) le_rfl)
  choose C _ hC using all_orders
  exact ⟨C, fun j _ Ω _ μ _ N M hm t s hst y x hx ho =>
    ⟨sites_ae_finite hm hst y x, hC j Ω μ N M hm t s hst y x hx ho⟩⟩

end TetrominoDeposition.Cell
