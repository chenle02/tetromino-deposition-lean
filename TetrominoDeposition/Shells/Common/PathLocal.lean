/-
Le Chen. Persistence of the entire local test on a fixed closed band. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Target
public import TetrominoDeposition.Shells.Interior.CylConfined
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Interior (cyl_persist time_mono)

namespace Path

variable {u b y W w v h B m L : ℝ} {X Y : AxisZ} {p : History}

def Agree (u b y W : ℝ) (X Y : AxisZ) : Prop :=
  ∀ t ∈ Icc u (u+b), ∀ z : Cell.Tag, z.1 ∈ siteWindow y (3*W) →
    (Launch X t z ↔ Launch Y t z)

lemma Agree.symm (he : Agree u b y W X Y) : Agree u b y W Y X :=
  fun t ht z hz => (he t ht z hz).symm

lemma Agree.segment (he : Agree u b y W X Y) (hw : w ≤ 3*W)
    (hp : Segment u b y w X p) : Segment u b y w Y p := by
  have ha : p.Across Y none p.first p.last := by
    apply cyl_persist (show p.Across X none p.first p.last from ⟨hp.1,rfl,rfl⟩) hp.2.2.2
    intro t ht z hz
    have hz' : |(z.1:ℝ)-y| ≤ w := hz
    exact he t ⟨(time_mono hp.2.1).trans ht.1,ht.2.trans (time_mono hp.2.2.1)⟩ z
      (hz'.trans hw)
  exact ⟨ha.1,hp.2⟩

lemma Agree.success (he : Agree u b y W X Y) (hw : w ≤ 3*W)
    (hp : Success v u (u+b) w h y X p) : Success v u (u+b) w h y Y p := by
  have hs := he.segment hw (p := p) ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hp.2.2.2.2⟩

lemma Agree.requirements (he : Agree u b y W X Y) (hW : 4 ≤ W)
    (hr : Requirements v B W m u y b L h X) : Requirements v B W m u y b L h Y := by
  obtain ⟨⟨p,hp⟩,hu,hn,hd⟩ := hr
  refine ⟨⟨p,he.success (by linarith) hp⟩,
    fun q hq => hu q (he.symm.segment le_rfl hq),?_,
    fun q hq => hd q (he.symm.segment le_rfl hq)⟩
  rintro ⟨q,r,hq,hr,hsep⟩
  exact hn ⟨q,r,he.symm.success le_rfl hq,he.symm.success le_rfl hr,hsep⟩

end Path

end TetrominoDeposition.Shells.Common
