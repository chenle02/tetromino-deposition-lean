/-
Le Chen. Nonnegative segments with inner endpoints remain in the enlarged band. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcEscape

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

variable {X Y : AxisZ} {v B W C u y b L h : ℝ}

/-- The excursion test uses the old score bound only for paths between
points in the large rectangle, with no restriction between the endpoints. -/
lemma exc_confined (hx : Cutting X) (hy : Cutting Y)
    (hm : ∀ t z, Launch X t z → Launch Y t z)
    (hn : ∀ t z, Launch Y t z → ¬ Launch X t z →
      t ∈ Ioo u (u+b) ∧ z.1 ∈ siteWindow y W)
    (hw : 2 ≤ W) (hL : 0 < L) (hc : 4*(C*B) ≤ L)
    (hr : Common.Requirements v B W (100*C) u y b L h Y)
    (hold : ∀ p : History, p.Valid X none → before u ≤ p.first → p.last ≤ after (u+b) →
      p.start ∈ siteWindow y (4*W) → p.finish ∈ siteWindow y (4*W) →
      p.centered v ≤ 4*(C*B)) :
    ∀ p : History, p.Valid Y none → before u ≤ p.first → p.last ≤ after (u+b) →
      p.start ∈ siteWindow y (W+1) → p.finish ∈ siteWindow y (W+1) →
      0 ≤ p.centered v → p.Confined none (siteWindow y (3*W)) := by
  have D : Exc.Bounds X Y v W L u b y :=
    ⟨hx,hy,hm,hn,hw,hL,hr.2.2.2,hr.2.1,
      fun q hq hi hj => (hold q hq.1 hq.2.1 hq.2.2 hi hj).trans hc⟩
  intro p hp hl hu hi hj he
  by_contra hout
  exact he.not_gt (D.escape (D.short p.steps.length) ⟨hp,hl,hu⟩ le_rfl hi hj hout)

end TetrominoDeposition.Shells.Count
