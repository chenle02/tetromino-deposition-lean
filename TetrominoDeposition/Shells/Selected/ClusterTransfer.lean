/-
Le Chen. A failure of frequent meetings forces a missed partition piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.ClusterRestrict
public import TetrominoDeposition.Shells.Diameter.SpecializeWide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Cluster

variable {X : AxisZ} {T s A r v w W d h : ℝ} {m n N : ℕ} {S : Scales}
  {site : Fin m → ℤ} {offer : Fin m → ℝ}

lemma meets (hcut : Cutting X) (hB : 0 ≤ S.B s)
    (hn : 0 < n) (hr : 0 < r) (hN : N*(n*r) = T) (hh : 4*(n*r) ≤ h)
    (hs : s ≤ n*r) (hd : A*S.B (n*r) ≤ d) (hw : w ≤ W)
    (hcost : ¬ ∃ p, Contender (slab 0 T X) (Free site offer) (S.B s) p ∧
      ¬ RangeCost S v s A p)
    (hwide : ¬ Wide 0 T (S.B s) w (.free site) offer X)
    (hmiss : ∀ j < N, ∀ right, ¬ Miss v T (j*(n*r)) r n W d site offer right X) :
    MeetsOften T h (S.B s) site offer X := by
  intro p hp right q hq x y hx hy hxy
  by_contra ha
  obtain ⟨j,hj,hl,hu⟩ := piece (mul_pos (Nat.cast_pos.mpr hn) hr) hN hh hx hy hxy
  have hc : RangeCost S v s A p := Classical.byContradiction fun hb => hcost ⟨p,hp,hb⟩
  exact hmiss j hj right (restrict_miss hcut hB hx hy hl hu hn hr hs hd hp hq ha hc
    (fun h => hwide (specialize_wide le_rfl hw h)))

end Cluster

end TetrominoDeposition.Shells.Selected
