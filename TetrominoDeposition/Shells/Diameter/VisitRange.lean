/-
Le Chen. The comparison window, with both faces retained for the range bound. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Frame
public import TetrominoDeposition.Shells.Diameter.WideProbe
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter.Frame

open Cell (AxisZ)

variable {F : Frame} {X : AxisZ} {p : History} {d : Layer}

lemma Ready.visits_span (hF : F.Ready) : F.s ≤ F.m*F.t := by
  have h : (1:ℝ) ≤ F.m := by exact_mod_cast hF.one
  linarith only [hF.t_ge,mul_le_mul_of_nonneg_right h (hF.s_pos.le.trans hF.t_ge)]

lemma Ready.visits_frame (hF : F.Ready) :
    before F.a ≤ before F.u ∧ before F.u ≤ before (F.u+F.m*F.t) ∧
      after (F.u+F.m*F.t) ≤ after (F.a+F.T) := by
  refine ⟨?_,?_,?_⟩
  · rcases hF.left.eq_or_lt with h|h
    · rw [h]
    · exact Prod.Lex.le_iff.mpr (.inl h)
  · have h := add_lt_add_right (hF.s_pos.trans_le hF.visits_span) F.u
    rw [add_zero] at h
    exact Prod.Lex.le_iff.mpr (.inl h)
  · rcases hF.right.eq_or_lt with h|h
    · rw [h]
    · exact Prod.Lex.le_iff.mpr (.inl h)

lemma visit_on (hF : F.Ready) (hp : slab F.a F.T X p)
    (hd : IsLayer none d) (hm : d ∈ Icc (before F.u) (after (F.u+F.m*F.t))) :
    p.On none d :=
  (slab_on hp).mpr ⟨hd,hF.visits_frame.1.trans hm.1,hm.2.trans hF.visits_frame.2.2⟩

lemma visit_within (hF : F.Ready) (hp : slab F.a F.T X p) :
    p.Within (before F.u) (before (F.u+F.m*F.t)) :=
  ⟨hp.2.1.trans_le hF.visits_frame.1,hF.visits_frame.2.1,
    ((splice_before_lt_after _).le.trans hF.visits_frame.2.2).trans_eq hp.2.2.symm⟩

lemma visit_radius (hF : F.Ready) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p) (hd : IsLayer none d)
    (hm : d ∈ Icc (before F.u) (after (F.u+F.m*F.t))) :
    |(p.site d:ℝ)-p.site F.c| ≤ F.R := by
  have h := hF.visits_frame.2.1.trans (splice_before_lt_after _).le
  have ha := visit_on hF hp (Or.inl rfl) ⟨le_rfl,h⟩
  have hb := visit_on hF hp (Or.inr (Or.inl rfl)) ⟨h,le_rfl⟩
  have hc := hr _ _ ha hb h
  change F.s ≤ F.u+F.m*F.t-F.u → _ at hc
  dsimp only [time,after,before,ofLex_toLex] at hc
  rw [add_sub_cancel_left] at hc
  exact ((hc hF.visits_span).2 d F.c (visit_on hF hp hd hm)
    (visit_on hF hp hF.layer hF.cut) hm hF.cut).trans hF.range_le

lemma visit_cost (hF : F.Ready) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p) :
    (p.restrict (before F.u) (before (F.u+F.m*F.t))).cost F.v ≤ F.m*F.b := by
  obtain ⟨hl,h,hu⟩ := visit_within hF hp
  have hc := hr (before F.u) (before (F.u+F.m*F.t)) ⟨.inl rfl,hl,h.trans hu⟩
    ⟨.inl rfl,hl.trans h,hu⟩ h
  dsimp only [time,before,ofLex_toLex] at hc
  rw [add_sub_cancel_left] at hc
  exact (le_abs_self _).trans ((hc hF.visits_span).1.trans hF.cost_le)

end TetrominoDeposition.Shells.Diameter.Frame
