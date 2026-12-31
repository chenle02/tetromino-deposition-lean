/-
Le Chen. I11b, P:sh-bar-count A2. A maximum on every good record, and all its strict
tests. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Trim
import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

universe u

private lemma maximum (hp : UprightPaths.{u}) {S : Scales} {v rate s : ℝ}
    (hv : 0 ≤ v) (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s)
    (e : Time) (z i j : ℤ) {n : Counts} (hn : good n) :
    ∃ w, FreeMaximum S v rate e s z i j n w := by
  let f (p : History) := Real.exp (rate * (centred v p / S.B s))
  let D := {p | FreeSegment S e s z i j n p ∧ Free.WordEnds (-((e:ℝ)+s)) p}
  let E := insert (0:ℝ) (f '' D)
  have hD : D.Finite := finite_trimmed hp hs hn
  have hE : E.Finite := (hD.image f).insert _
  have hne : E.Nonempty := ⟨0,.inl rfl⟩
  have hm := hne.isGreatest_csSup hE
  refine ⟨sSup E,?_,?_⟩
  · rcases hm.1 with he|⟨p,hp,he⟩
    · exact .inl he
    · exact .inr ⟨p,hp.1,he⟩
  · rintro w (he|⟨p,hp,rfl⟩)
    · exact hm.2 (.inl he)
    obtain ⟨q,hq,he,hc⟩ := trim hv (segment_iff.mp hp)
    have hh : f p ≤ f q := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hb.le) hr.le)
    exact hh.trans (hm.2 (.inr ⟨q,⟨segment_iff.mpr hq,he⟩,rfl⟩))

/-- The maximum includes zero for missing connections. On a good record
each strictly smaller exponential threshold is witnessed on the grid. -/
lemma attainment (hp : UprightPaths.{u}) {S : Scales} {v rate s : ℝ}
    (hv : 0 ≤ v) (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s)
    (e : Time) (z i j : ℤ) {n : Counts} (hn : good n) :
    ∃ w, FreeMaximum S v rate e s z i j n w ∧ 0 ≤ w ∧
      ∀ b, SomeHit S v e s z i j b n ↔ Real.exp (rate * (b / S.B s)) < w := by
  obtain ⟨w,hw⟩ := maximum hp hv hr hs hb e z i j hn
  refine ⟨w,hw,hw.2 (.inl rfl),fun b => ⟨?_,?_⟩⟩
  · rintro ⟨l,r,_,p,hp,hi,hj,hb'⟩
    have hseg : FreeSegment S e s z i j n p := segment_iff.mpr
      ⟨hp.1,(Selected.before_mono l.property.1.1).trans_eq hp.2.1.symm,
        hp.2.2.trans_le (Selected.after_mono r.property.1.2),hi,hj⟩
    exact (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hb' hb) hr)).trans_le
      (hw.2 (.inr ⟨p,hseg,rfl⟩))
  · intro h
    rcases hw.1 with h0|⟨p,hseg,rfl⟩
    · exact ((Real.exp_pos _).not_ge (h.trans_eq h0).le).elim
    · exact approximate hn.1 hv hs hseg ((div_lt_div_iff_of_pos_right hb).mp
        (lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp h) hr.le))

end TetrominoDeposition.Sh.Upright.A2
