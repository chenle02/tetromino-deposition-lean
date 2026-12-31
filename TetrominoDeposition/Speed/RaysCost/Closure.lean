/-
Le Chen. A4 of the affine rays assembly. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysCost.Cost
public import TetrominoDeposition.Speed.RaysCost.Slabs

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Speed

open Rays RaysCost

theorem affineCost.{v} : AffineCost.{v} := by
  intro aff Ω _ X l r u ν h hp paths μ₁ μ₂ hl hr el er small
  have htop := scale_top paths
  have hc := cost hp (htop.eventually (eventually_gt_atTop 0)) hl hr el er small
  exact ⟨hc,slabs aff hp htop hc⟩

end TetrominoDeposition.Speed
