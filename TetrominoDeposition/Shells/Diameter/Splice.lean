/-
Le Chen. Ordinary cuts, fixed-end replacements, insertions and panel sums. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SpliceInsert
public import TetrominoDeposition.Shells.Diameter.SplicePanels

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

/-- The same whole-pair offer survives, even when the set of
competitors does not have an attained maximum. -/
lemma splice_offer {X Y : AxisZ} {a T t s : ℝ} {z : Cell.Tag} {f : Price} {p : History}
    (h : Cutting X) (h' : Cutting Y) (hquiet : ∀ u, ¬ Launch X t u)
    (hnew : ∀ r u, Launch Y r u ↔ Launch X r u ∨ (r = t ∧ u = z))
    (hp : Scores (slab a T X) f p s) :
    ∃ q r, Scores (slab a T Y) f q r ∧ s ≤ r := by
  obtain ⟨hp,r,hr,rfl⟩ := hp
  obtain ⟨q,hq,hi,hj,hs⟩ := splice_insert h h' hquiet hnew hp
  exact ⟨q,_,⟨hq,r,by rwa [hi,hj],rfl⟩,add_le_add le_rfl (Int.cast_le.mpr hs)⟩

end TetrominoDeposition.Shells.Diameter
