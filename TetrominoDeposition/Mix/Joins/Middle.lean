/-
Le Chen. Proof of L:mix-a35, seventh part, deterministic: when all links
between neighbouring grid points are good, one route leads from the last grid point near the
upper end to the last grid point near the lower end, and its cost is summed over the levels.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Ring.Join.Based
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Real

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join

/-- The route through the grids. -/
lemma middle_of_good {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {o v D t z ts D' K u C₂ L : ℝ} {J : ℕ} {n : Counts} {m : Marks}
    (hD : 1 ≤ D) (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u)
    (ht : 0 < t) (hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j)
    (hD' : (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 ≤ D') (hK : 0 ≤ K)
    (hL : ∀ I : ℕ, ∑ j ∈ Finset.range I, (2 * levelLen t j / t) ^ a * (u + j) ^ (2 * a)⁻¹ ≤
      L * u ^ (2 * a)⁻¹)
    (gT : ∀ j < J, ∀ τ ∈ topLinksAt o D t z (D * B t ^ 2) ts D' B u j,
      linkOK n m v K (2 * a)⁻¹ (12 * (u + j)) B τ)
    (gB : ∀ j < J, ∀ τ ∈ botLinksAt o D t z (D * B t ^ 2) ts D' B u j,
      linkOK n m v K (2 * a)⁻¹ (12 * (u + j)) B τ)
    (gC : ∀ τ ∈ centralLinksAt o D t z (D * B t ^ 2) ts D' B u,
      linkOK n m v K (2 * a)⁻¹ u B τ)
    {s r : Time} {x y : ℤ} (ho : 0 ≤ o) (hos : o ≤ s) (hr : (r : ℝ) ≤ o + D * t)
    (h1 : t / 2 ≤ (r : ℝ) - s) (h2 : (r : ℝ) - s ≤ 2 * t) (hx : |(x : ℝ) - z| ≤ D * B t ^ 2)
    (hy : |(y : ℝ) - z| ≤ D * B t ^ 2) :
    ∃ cs q, Route n m (gridUp (levelLen t J) s).toNNReal (gridSite (mesh B t J) x)
        (Ioc (gridUp (levelLen t J) s).toNNReal (gridDown (levelLen t J) r).toNNReal) cs
        (gridSite (mesh B t J) y) q ∧
      v * (((gridDown (levelLen t J) r).toNNReal : ℝ) - (gridUp (levelLen t J) s).toNNReal) - q ≤
        (2 * K * R * 12 ^ (2 * a)⁻¹ * L + 2 * K) * B t * u ^ max (2 * a)⁻¹ 1 := by
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  have hD3 : 8 / 3 + 2 / B t₀ ^ 2 ≤ D' := by
    have : (8 : ℝ) / 3 ≤ (2 * D + 1) * (8 / 3) := by nlinarith
    linarith
  have h0fit : C₂ * u ≤ levelLen t 0 := by simpa using hfit 0 (Nat.zero_le _)
  have top := top_chain_at hR hts hC₂ hC₂t hu ht hfit hD3 gT (r := r) (x := x) ho (by linarith)
    hr hx
  have bot := bot_chain_at hR hts hC₂ hC₂t hu ht hfit hD3 gB (s := s) (y := y) hos
    (by linarith) hy
  have cen := central_link_at hR hD hts hC₂ hC₂t hu ht h0fit hD' gC hos hr h1 h2 hx hy
  have hgap := central_gap ht hs0 h1 h2
  have o1 : (gridUp (levelLen t J) s).toNNReal ≤ (gridUp (levelLen t 0) s).toNNReal :=
    Real.toNNReal_le_toNNReal (up_le ht hs0 J)
  have o2 : (gridUp (levelLen t 0) s).toNNReal ≤ (gridDown (levelLen t 0) r).toNNReal :=
    Real.toNNReal_le_toNNReal (by linarith)
  have o3 : (gridDown (levelLen t 0) r).toNNReal ≤ (gridDown (levelLen t J) r).toNNReal :=
    Real.toNNReal_le_toNNReal (down_le ht J)
  obtain ⟨cs, q, hq, hc⟩ := join_cost (o1.trans o2) o3 top (join_cost o1 o2 cen bot)
  have cost := total_cost hR (v := 0) (A := 0) hK hC₂t hu ht hfit hL (by simp) h1 h2
  rw [zero_mul, add_zero, add_zero] at cost
  exact ⟨cs, q, hq, hc.trans cost⟩

end TetrominoDeposition.Mix.Joins
