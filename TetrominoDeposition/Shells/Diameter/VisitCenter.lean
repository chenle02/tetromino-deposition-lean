/-
Le Chen. The start bin and a comparison box near the prescribed cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.VisitRange
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter.Frame

open Cell (AxisZ)

variable {F : Frame} {X : AxisZ} {p : History} {d : Layer}

lemma Ready.visit_pos (hF : F.Ready) : 0 < F.R := by
  linarith only [hF.W_pos,hF.wide]

lemma Ready.visit_gap (hF : F.Ready) : F.S.B F.s < F.b := by
  linarith only [hF.sB,hF.slack]

lemma visit_position (hF : F.Ready) (hX : Cutting X) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p)
    (hstart : |(p.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W)
    (hd : IsLayer none d) (hm : d ∈ Icc (before F.u) (after (F.u+F.m*F.t))) :
    |(p.site d:ℝ)| ≤ (F.G-1)*F.W := by
  have ht : F.s ≤ F.T := by linarith only [hF.visits_span,hF.left,hF.right]
  have h : before F.a ≤ after (F.a+F.T) :=
    hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2)
  have ha := (slab_on (c := before F.a) hp).mpr ⟨.inl rfl,le_rfl,h⟩
  have hb := (slab_on (c := after (F.a+F.T)) hp).mpr ⟨.inr (.inl rfl),h,le_rfl⟩
  have hc := hr _ _ ha hb h
  dsimp only [time,before,after,ofLex_toLex] at hc
  rw [add_sub_cancel_left] at hc
  have he := visit_on hF hp hd hm
  have hg := (hc ht).2 d _ he ha ((slab_on hp).mp he).2 ⟨le_rfl,h⟩
  rw [splice_start hX hp.1,hp.2.1] at hstart
  rw [abs_le] at hg ⊢
  constructor <;> linarith only [hg.1,hg.2,hstart,le_abs_self (p.site (before F.a):ℝ),
    neg_le_abs (p.site (before F.a):ℝ)]

lemma visit_center (hF : F.Ready) (hX : Cutting X) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p)
    (hstart : |(p.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W) :
    ∃ j ∈ F.boxes, |(p.site F.c:ℝ)-j*F.R| ≤ F.R := by
  have h := visit_position hF hX hp hr hstart hF.layer hF.cut
  have h' : F.W ≤ F.R := by linarith only [hF.W_pos,hF.wide]
  have he := h.trans (mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hF.G_ge))
  exact ⟨_,grid_cover hF.visit_pos he⟩

lemma visit_bin (hF : F.Ready) (hX : Cutting X) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p)
    (hstart : |(p.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W) :
    ⌊((splicePanel p F.u F.t 0).start:ℝ)/F.W⌋ ∈ F.boxes := by
  change ⌊(p.site (spliceFace F.u F.t 0):ℝ)/F.W⌋ ∈ F.boxes
  rw [spliceFace_zero]
  have h := hF.visits_frame.2.1.trans (splice_before_lt_after _).le
  exact (grid_cover hF.W_pos (visit_position hF hX hp hr hstart (.inl rfl) ⟨le_rfl,h⟩)).1

end TetrominoDeposition.Shells.Diameter.Frame
