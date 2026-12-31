/-
Le Chen. Polynomial depth cost in the short search. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedRecoveryTarget
public import TetrominoDeposition.Cell.FixedCountDepth

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

private lemma depth_power {K R D n : ℝ} (hk : 1 ≤ K) (hr : 0 ≤ R) (hkr : 8*R+1 ≤ K)
    (hn : 0 ≤ n) (hd : n ≤ 8*D+1) (j : ℕ) :
    n^(j+1) ≤ K^(j+1) * (1 + Real.exp (-R) * Real.exp (((j:ℝ)+1)*8*D)) := by
  have e : 1 ≤ 1 + Real.exp (-R) * Real.exp (((j:ℝ)+1)*8*D) :=
    le_add_of_nonneg_right (by positivity)
  rcases le_total n K with h | h
  · exact (pow_le_pow_left₀ hn h _).trans (le_mul_of_one_le_right (by positivity) e)
  have a : n ≤ K * Real.exp (8 * (D - R)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    nlinarith
  refine (pow_le_pow_left₀ hn a _).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_left zero_le_one)
  nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) hr]

/-- Apply the depth exponential moment at a fixed parameter. Subtract
a threshold proportional to x to get a bounded exponential remainder. -/
lemma short_search (j : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (N : Ω → Counts) (M : Ω → Bits) (α : unitInterval),
      MarkedClocks α μ N M → ∀ (t s : Time), s ≤ t → ∀ (y : ℤ) (h x : ℝ),
        1 ≤ x → (t:ℝ) - s ≤ 2*x →
        moment μ N M t s y (j+1) h ≤ ENNReal.ofReal (2 * (K*x)^(j+1)) := by
  let θ := ((j:ℝ)+1)*8
  let L := 48 * Real.exp θ
  let K := 8*L+1
  have hl : 0 < L := by unfold L; positivity
  have hk : 1 ≤ K := by unfold K; linarith
  refine ⟨K, hk, fun Ω _ μ _ N M α hc t s hst y h x hx ht => ?_⟩
  let D := fun w => (scoreDepth (N w) y ⟨(s,t),hst⟩ .output : ℝ)
  have hd : Integrable (fun w => Real.exp (θ * D w)) μ ∧
      (∫ w, Real.exp (θ * D w) ∂μ) ≤ Real.exp (Real.exp θ * (24 * ((t:ℝ) - s))) :=
    (full_depth hc.1 y ⟨(s,t),hst⟩ .output).2.2.2.2 θ
  let g := fun w => (K*x)^(j+1) * (1 + Real.exp (-(L*x)) * Real.exp (θ * D w))
  have hi : Integrable g μ :=
    ((integrable_const (1:ℝ)).add (hd.1.const_mul _)).const_mul _
  refine le_trans (b := ENNReal.ofReal (∫ w, g w ∂μ)) ?_ ?_
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => by unfold g; positivity)]
    refine lintegral_mono_ae ?_
    filter_upwards [search_event hc.1] with w hw
    have hb : (count (N w) (marks (M w)) t s y h : ℝ) ≤ 8 * D w + 1 := by
      unfold D
      exact_mod_cast count_depth hw.1 hw.2 hst (marks (M w)) y h
    have hkr : 8 * (L*x) + 1 ≤ K*x := by unfold K; nlinarith
    have hn := depth_power (one_le_mul_of_one_le_of_one_le hk hx)
      (by positivity) hkr (Nat.cast_nonneg _) hb j
    simpa only [g, θ, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
      ENNReal.ofReal_le_ofReal hn
  · apply ENNReal.ofReal_le_ofReal
    have he := hd.2.trans (Real.exp_le_exp.mpr (show Real.exp θ * (24 * ((t:ℝ)-s)) ≤ L*x
      by unfold L; nlinarith [mul_le_mul_of_nonneg_left ht (Real.exp_pos θ).le]))
    have hi' := mul_le_mul_of_nonneg_left he (Real.exp_pos (-(L*x))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hi'
    unfold g
    rw [integral_const_mul, integral_add (integrable_const _) (hd.1.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end FixedCount

end TetrominoDeposition.Cell
