/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchConstants.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Exchange.MatchConstants
public import TetrominoDeposition.Sh.UprightMatch.Join

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

/-- A short piece of p between two strips, where the changed clocks Y agree with X. It costs
at least -ηB, and it moves at most ηW if its cost is at most A B. -/
theorem short_join {X Y : AxisZ} {o : ZeroOption} {p : History} (hY : Cutting Y)
    (hp : p.Valid Y o) {c d v ρ W B K A L δ η : ℝ} (h1 : p.On o (after c))
    (h0 : p.On o (before d)) (hcd : c < d) (hs : SeesSame Y X p (after c) (before d))
    (hT : Swaps.BoundedPaths X o v ρ W B 8 K A L δ η) (n₁ : |c| ≤ 8*ρ) (n₂ : |d| ≤ 8*ρ)
    (hK : |(p.site (after c):ℝ)| ≤ K*W) (hδ : d - c ≤ δ*ρ) :
    -(η*B) ≤ (cost v (p.restrict (after c) (before d))) ∧
      ((cost v (p.restrict (after c) (before d))) ≤ A*B →
        |(p.site (before d):ℝ) - p.site (after c)| ≤ η*W) := by
  have hab : after c ≤ before d := PassageAgreement.after_le_before.mpr hcd
  have hq := portion_any hY hp h1 h0 hab hs
  have h := hT _ hq.1.1 n₁ n₂ (.inl (by rw [hq.2.1]; exact hK))
  refine ⟨h.2.1 hδ,fun hc => ?_⟩
  have h2 := ((h.2.2 hc).2 _ _ (on_first hq.1.1) (on_last hq.1.1) hab n₁ n₂).2 hδ
  change |((p.restrict (after c) (before d)).site (before d):ℝ) -
    (p.restrict (after c) (before d)).site (after c)| ≤ η*W at h2
  rwa [cut_site hY hp h1 h0 ⟨hab,le_rfl⟩,cut_site hY hp h1 h0 ⟨le_rfl,hab⟩] at h2

end TetrominoDeposition.Sh.Upright.MatchPort
