/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountOrders.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountCap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical

universe u

lemma envelope_mono {C D γ h : ℝ} (hc : 0 ≤ C) (hcd : C ≤ D) (hh : 0 ≤ h) :
    C * Real.exp (C * h^γ) ≤ D * Real.exp (D * h^γ) := by
  exact mul_le_mul hcd (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcd
    (Real.rpow_nonneg hh _))) (Real.exp_pos _).le (hc.trans hcd)

lemma enlarge_allowance {C H γ h : ℝ} (hc : 0 < C) (hH : 1 ≤ H) (hg : 0 ≤ γ)
    (hh : 1 ≤ h) :
    C * Real.exp (C * (H*h)^γ) ≤ C * H^γ * Real.exp (C * H^γ * h^γ) := by
  rw [Real.mul_rpow (zero_le_one.trans hH) (zero_le_one.trans hh),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le
    (Real.one_le_rpow hH hg)) (Real.exp_pos _).le

lemma order_of_count {m n : ℕ} {q : ℝ} {j : ℕ} (hm : m ≤ n)
    (hq : 1 ≤ q) (hj : q ≤ j) : (m : ℝ)^q ≤ (n : ℝ)^j := by
  have hq0 := zero_lt_one.trans_le hq
  rcases Nat.eq_zero_or_pos n with e | e
  · subst n
    rw [Nat.eq_zero_of_le_zero hm,Nat.cast_zero,Real.zero_rpow hq0.ne']
    exact pow_nonneg le_rfl _
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hm) hq0.le).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast e) hj)

/-- Only the upper estimate for large h and long age at integer orders
is required. The age polynomial and lower cutoff may depend on the order. -/
theorem count_of_large_ages (hw : WordLaw) (hm : PathMaxima) (hs : ScoreMaxima)
    (hrd : AnchorReader.{u}) (ha : AnchorMoments.{u}) {lam : ℝ} (hl : lam < 1)
    (htail : ∀ j : ℕ, 1 ≤ j → ∃ H A b K : ℝ, 1 ≤ H ∧ 0 ≤ A ∧ 0 ≤ b ∧ 0 < K ∧
      ∀ (S : Type u) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
        (M : S → Counts), Clocks μ M → ∀ t r : Time, r ≤ t → ∀ h : ℝ, H ≤ h →
          A * h^b < (r : ℝ) →
          (∫ ω, (count (M ω) t r h : ℝ)^j ∂μ) ≤ K * Real.exp (K * h^(1-lam))) :
    ∃ C : ℝ → ℝ, (∀ q, 1 ≤ q → 0 < C q) ∧ CountMoments.{u} lam C := by
  let γ := 1-lam
  have hg : 0 < γ := sub_pos.mpr hl
  have aux : ∀ q : ℝ, 1 ≤ q → ∃ D : ℝ, 0 < D ∧
      ∀ (S : Type u) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
        (M : S → Counts), Clocks μ M → ∀ t r : Time, r ≤ t → ∀ h : ℝ, 1 ≤ h →
          (∫ ω, (count (M ω) t r h : ℝ)^q ∂μ) ≤ D * Real.exp (D * h^γ) := by
    intro q hq
    let j := ⌈q⌉₊
    have hqj : q ≤ (j : ℝ) := Nat.le_ceil q
    have hj' := hq.trans hqj
    have hj : 1 ≤ j := by exact_mod_cast hj'
    obtain ⟨H,A,b,K,hH,hA,hb,hK,ht⟩ := htail j hj
    obtain ⟨L,hL,hshort⟩ := short_age hw hm hs hrd ha hj' hA hb hg
    let D := max L K
    have hD : 0 < D := hL.trans_le (le_max_left _ _)
    have hH' := zero_lt_one.trans_le hH
    refine ⟨D * H^γ, by positivity, ?_⟩
    intro S _ μ _ M hc t r hr h hh
    have hhh := le_mul_of_one_le_left (zero_le_one.trans hh) hH
    have hHH := le_mul_of_one_le_right hH'.le hh
    have hpos := zero_le_one.trans (hh.trans hhh)
    have hi := (count_cap hw hm hs hrd ha hc t r hr h hq).2.2.1
    have hi' := (count_cap hw hm hs hrd ha hc t r hr (H*h) hj').2.2.1
    simp only [Real.rpow_natCast] at hi'
    refine le_trans (integral_mono_ae hi hi' ?_) ?_
    · filter_upwards [hrd.2 S μ M hc] with ω hω
      exact order_of_count (count_mono hm hω.1 t r hhh) hq hqj
    refine le_trans ?_ (enlarge_allowance hD hH hg.le hh)
    rcases le_or_gt (r : ℝ) (A*(H*h)^b) with hsml | hlong
    · have e := hshort S μ M hc t r hr (H*h) (hh.trans hhh) hsml
      simp only [Real.rpow_natCast] at e
      exact e.trans (envelope_mono hL.le (le_max_left _ _) hpos)
    · exact (ht S μ M hc t r hr (H*h) hHH hlong).trans
        (envelope_mono hK.le (le_max_right _ _) hpos)
  choose! C hC hqC using aux
  refine ⟨C,hC,?_⟩
  intro q hq S _ μ _ M hc t r hr h hh
  have hv := count_cap hw hm hs hrd ha hc t r hr h hq
  exact ⟨hv.1,hv.2.1,hv.2.2.1,hqC q hq S μ M hc t r hr h hh⟩

end TetrominoDeposition.Sh.UprightSpatial.Positions
