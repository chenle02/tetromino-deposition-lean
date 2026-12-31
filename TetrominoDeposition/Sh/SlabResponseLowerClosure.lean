/-
Le Chen. T:sh-order. The proof of SlabResponseLower. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Response.Gate

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame Endgame.Curvature

universe u

open Response in
/-- **W6.** -/
theorem slabResponseLower : SlabResponseLower.{u} := by
  intro ρ hρ v b A₀ C₀ c₀ t₀ hA₀ hC₀ hc₀ hb ν _ d hd hw hmom _ C c t₂ hC hc
  obtain ⟨G, t₁, hG, h₁⟩ := hmom 1 le_rfl
  obtain ⟨H, A, J, hH, hh, hA, hA', hJ, hj⟩ :=
    constants hC hc hG (by exact_mod_cast hd : 0 < (d : ℝ))
  refine ⟨1 / (2 * Real.exp ((J + 2 * (A + 1) * H) * H / d) * H ^ 2), max t₀ (max t₁ t₂),
    by positivity, ?_⟩
  intro Ω _ P _ N hN hT t ht hD
  have ht2 : (t : Time) ≤ 2 * (t : Time) := by
    rw [two_mul]; exact le_add_of_nonneg_right bot_le
  exact lower_at hN hρ hw hd hc hH hh hA hJ hj (hb t ((le_max_left ..).trans ht)).1
    (h₁ Ω P N hN hT t ((le_max_left ..).trans ((le_max_right ..).trans ht)) t ht2 0)
    ((le_max_right ..).trans ((le_max_right ..).trans ht)) hD

end TetrominoDeposition.Sh
