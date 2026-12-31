/-
Le Chen. Unit A3 AffineCombination: `Translates` from `Paths` via the
one-window staircase family at all sufficiently large times. Uses `D` growth
and scaling (`eventually_one_le_D`, `D_mul_le`) and `exists_k_scale` for the
piece count, with radius `C k^{3/4} + 10` and probability `1/(2k)` fixed before
the number of translates.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.StairFamily

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma translates_of_offset {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {u ν h θ : ℝ} (hp : Paths X u ν h) (hθ : offset h θ) :
    Translates X (u + θ) u ν := by
  unfold Paths at hp
  dsimp only at hp
  obtain ⟨hm, hc, hnb, ht, C, hC, hP⟩ := hp
  unfold Translates
  intro ε hε
  obtain ⟨k, hk1, hkscale⟩ := exists_k_scale C ε hC hε
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hM_pos : 0 < C * (k : ℝ) ^ ((3 : ℝ) / 4) :=
    mul_pos hC (Real.rpow_pos_of_pos hkpos _)
  have hR_pos : 0 < C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10 := by linarith only [hM_pos]
  have hp_pos : 0 < (1 / (2 * (k : ℝ)) : ℝ) := by positivity
  refine ⟨1 / (2 * (k : ℝ)), C * (k : ℝ) ^ ((3 : ℝ) / 4) + 10, hp_pos, hR_pos, ?_⟩
  intro m
  obtain ⟨A, hA, hgrid⟩ := exists_grid_b hR_pos m
  refine ⟨A, hA, ?_⟩
  have hpull : ∀ᶠ T : ℝ in atTop,
      ∃ E : Set Ω, MeasurableSet E ∧ 1 / 2 ≤ X.law.real E ∧
        ∀ᵐ ω ∂X.law, ω ∈ E → inStrip X (u + θ) ν ((k : ℝ) * T)
          (C * D X u ((k : ℝ) * T)) (C * D X u ((k : ℝ) * T)) 0 true ω := by
    have hlim := nat_mul_tendsto k hk1
    filter_upwards [hlim.eventually hP] with T hT
    exact hT θ hθ
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_one_le_D X u hm hc ht, hpull] with T hT hd1 hpath
  dsimp only
  exact stair_events_at_T hm hc ht hT hd1 hk1 hC hε hkscale hgrid hpath

end A3
end Rays
end TetrominoDeposition.Speed
