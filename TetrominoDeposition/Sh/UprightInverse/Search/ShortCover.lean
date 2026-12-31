/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/ShortCover.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Association
public import TetrominoDeposition.Sh.UprightInverse.Search.ShortBlock

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical
open Cell.Shortfall (near indices cover_index)

lemma short_cover {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hN : Clocks P N)
    (t : Time) (R : ℤ → ℤ → ℝ) {d B A ρ : ℝ} {n : ℕ}
    (hd : 0 < d) (hA : 1 ≤ A) (hn : 1 ≤ n) (h : d*B^2 ≤ 2*(n:ℝ)) (hρ : 0 < ρ)
    (hl : ∀ z : ℤ, ρ ≤ P.real {ω | endpointBound (N ω) t {y | near n z y} R}) :
    ρ ^ (indices d A).card ≤
      P.real {ω | endpointBound (N ω) t {y | |(y:ℝ)| ≤ A * B^2} R} := by
  let J := fun j : ↥(indices d A) => {y | near n (j.val * n) y}
  have hs := endpoint_product hN t J (fun _ => R)
  refine le_trans ?_ (hs.trans (measureReal_mono ?_))
  · rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hρ.le) (fun j _ => hl (j.val * n))
  intro ω hω y hy x q hq
  have hi : y ∈ Ring.exitStarts 0 (A * B^2) := by
    rw [Ring.Escape.exitStarts_iff, sub_zero]
    exact hy
  obtain ⟨j,hj⟩ := cover_index hd hA hn h hi
  exact hω j y hj x q hq

lemma short_radius {ρ δ K : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ K*d^2 ≤ ρ/2*δ^4 := by
  obtain ⟨r,hr,hr'⟩ := Cell.Shortfall.choose_size (half_pos hρ) hδ hK
  have hd := lt_min hr zero_lt_one
  exact ⟨min r 1,hd,min_le_right _ _,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (min_le_left r 1) 2) hK.le).trans hr'⟩

/-- The penalty threshold depends on the one-site probability, independently
of the number of windows needed for the eventual output interval. -/
lemma short_threshold {ρ δ C c : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hC : 0 < C) (hc : 0 < c) :
    ∃ u θ : ℝ, 1 ≤ u ∧ C * Real.exp (-(c*u)) ≤ ρ/2 ∧
      0 < θ ∧ θ ≤ 1 ∧ θ * (u + δ) = δ / 2 := by
  let u := max 1 (C / (ρ/2) / c)
  have hu : 0 < u := lt_of_lt_of_le (by positivity : 0 < C / (ρ/2) / c) (le_max_right _ _)
  have hcst : C * Real.exp (-(c*u)) ≤ ρ/2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm,
      ← div_le_iff₀ (half_pos hρ)]
    have h := (div_le_iff₀ hc).mp (show C / (ρ/2) / c ≤ u from le_max_right _ _)
    linarith only [h,Real.add_one_le_exp (c*u)]
  have hsum : 0 < u + δ := by positivity
  exact ⟨u,(δ/2)/(u+δ),le_max_left _ _,hcst,by positivity,
    (div_le_iff₀ hsum).mpr (by linarith),div_mul_cancel₀ _ hsum.ne'⟩

end TetrominoDeposition.Sh.Upright.Inverse.Search
