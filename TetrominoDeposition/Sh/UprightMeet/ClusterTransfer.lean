/-
Le Chen. I10i V.2. Transfer the missed-piece tests to both extreme paths. Book, Chapter
20. Adapts Shells.Selected.ClusterTransfer.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.ClusterRestrict

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Variables (Scales)
open Selected.Cluster (piece)

variable {X : AxisZ} {T s A r v w W d h : ℝ} {m n N : ℕ} {S : Scales}
  {site : Fin m → ℤ} {offer : Fin m → ℝ}

lemma cluster_meets (hB : 0 ≤ S.B s)
    (hn : 0 < n) (hr : 0 < r) (hN : N*(n*r) = T) (hh : 4*(n*r) ≤ h)
    (hs : s ≤ n*r) (hd : A*S.B (n*r) ≤ d) (hw : w ≤ W)
    (hex : ∀ right, ∃ p, Chosen T site offer right X p)
    (hcost : ∀ p, Near X 0 T (Free site offer) (S.B s) p → PieceCost S v s A p)
    (hwide : ¬ Priced.Wide 0 T (S.B s) w (.free site) offer X)
    (hmiss : ∀ j < N, ∀ right, ¬ Miss v T (j*(n*r)) r n W d site offer right X) :
    MeetsOften T h (S.B s) site offer X := by
  refine ⟨hex,?_⟩
  intro p hp right q hq x y hx hy hxy
  by_contra ha
  obtain ⟨j,hj,hl,hu⟩ := piece (mul_pos (Nat.cast_pos.mpr hn) hr) hN hh hx hy hxy
  exact hmiss j hj right
    (restrict_miss hB hx hy hl hu hn hr hs hd hw hp hq ha (hcost p hp) hwide)

end TetrominoDeposition.Sh.Upright.Trace.Meet
