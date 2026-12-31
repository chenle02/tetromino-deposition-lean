/-
Le Chen. Replay a positive segment on a larger set of marked launches. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Target
public import TetrominoDeposition.Shells.Transfers.LiftFill
public import TetrominoDeposition.Shells.Transfers.Trim

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Interior (Loose loose_of_across)
open Transfers (lift_fill trim_success)

/-- The launch inclusion is needed only at sites occupied by the old segment.
Both endpoint decisions are retained, even for a single instantaneous stay. -/
lemma success_mono {v u b W h y : ℝ} {X Y : AxisZ}
    (hx : RegularAxis X) (hy : RegularAxis Y) (hv : 0 ≤ v) (hh : 0 < h)
    (hinc : ∀ t ∈ Icc u (u+b), ∀ z : Cell.Tag, z.1 ∈ siteWindow y W →
      Launch X t z → Launch Y t z)
    (hs : ∃ p, Success v u (u+b) W h y X p) :
    ∃ p, Success v u (u+b) W h y Y p := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq,⟨l,r,hl,_,hf,he⟩,_⟩ := trim_success hv hh hp
  have ho := loose_of_across (show q.Across X none (before l) (after r) from ⟨hq.1,hf,he⟩)
  have ht : Loose Y l r q := by
    refine ⟨hf,he,ho.order,fun d hd => ?_⟩
    obtain ⟨ha,he',hs',z,hz,hi,hx'⟩ := ho.action d hd
    obtain ⟨hon,e,hr⟩ := Selected.action_before hq.1 d hd
    refine ⟨ha,he',hs',z,hz,hi,?_⟩
    rw [Selected.launch_unique hx hx' hr]
    apply hinc _ _ _ (hq.2.2.2.1 _ hon) hr
    exact ⟨Prod.Lex.monotone_fst _ _ (hq.2.1.trans hon.2.1),
      Prod.Lex.monotone_fst _ _ (hon.2.2.trans hq.2.2.1)⟩
  obtain ⟨w,hw,hsite,hr⟩ := lift_fill ht hy hl
  have hf' : w.first = q.first := hw.2.1.trans hf.symm
  have he' : w.last = q.last := hw.2.2.trans he.symm
  refine ⟨w,hw.1,hq.2.1.trans_eq hf'.symm,he'.trans_le hq.2.2.1,?_,?_⟩
  · intro c hc
    rw [hsite]
    exact hq.2.2.2.1 c ⟨hc.1,by rw [← hf',← he']; exact hc.2⟩
  · apply hq.2.2.2.2.trans
    rw [History.centered,History.centered,History.duration,History.duration,hf',he']
    exact sub_le_sub (Int.cast_le.mpr hr) le_rfl

end TetrominoDeposition.Shells.Common
