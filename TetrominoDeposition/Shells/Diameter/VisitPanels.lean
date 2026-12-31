/-
Le Chen. Counting bridges by projection to the usable panel indices. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.VisitBridge
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter.Frame

open Cell (AxisZ)

variable {F : Frame} {X : AxisZ} {p : History} {j : ℤ} {f : Price}
  {floor : Option ℝ} {y s : ℝ}

lemma visit_many (hF : F.Ready) (hX : Cutting X) (hu : F.usable X)
    (hp : Scores (slab F.a F.T X) f p y) (hr : RangeCost F.S F.v F.s F.L p)
    (hstart : |(p.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W)
    (hj : |(p.site F.c:ℝ)-j*F.R| ≤ F.R) (hc : Clears F.a F.T f (F.box j) floor X s)
    (hy : s-y ≤ F.S.B F.s) :
    ∃ I : Finset (ℕ × ℤ), I ⊆ F.tests ∧ F.m ≤ 2*I.card ∧ ∀ i ∈ I, F.bridge f floor j i X := by
  classical
  obtain ⟨ha,hb,hs⟩ := splice_panels hX hp.1.1 (hF.s_pos.le.trans hF.t_ge)
    (visit_within hF hp.1) F.v
  obtain ⟨J,hJ,hsize,hgood⟩ := hu _ ha hb (visit_bin hF hX hp.1 hr hstart)
    (hs.trans_le (visit_cost hF hp.1 hr))
  let I := F.tests.filter (fun i => F.bridge f floor j i X)
  have hsub : J ⊆ I.image Prod.fst := by
    intro i hi
    obtain ⟨hd,hk⟩ := hgood i hi
    obtain ⟨k,ht,hb⟩ := visit_bridge hF hX hp hr hj hc hy (Finset.mem_range.mp (hJ hi)) hd hk
    exact Finset.mem_image.mpr ⟨(i,k),Finset.mem_filter.mpr ⟨ht,hb⟩,rfl⟩
  have hn := (Finset.card_le_card hsub).trans Finset.card_image_le
  exact ⟨I,Finset.filter_subset _ _,hsize.trans (Nat.mul_le_mul_left 2 hn),
    fun _ hi => (Finset.mem_filter.mp hi).2⟩

end TetrominoDeposition.Shells.Diameter.Frame
