/-
Le Chen. The free exponential maximum is attained, including the missing and empty cases.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.WordFinite
import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)
open Interior (certTimes)

variable {S : Scales} {v rate a s : ℝ} {z i j : ℤ} {X : AxisZ}

private lemma word_max (hx : RegularAxis X) (hc : Cutting X) (hf : FiniteSearch X)
    (hv : 0 ≤ v) (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s) :
    ∃ w : ℝ, Moment S v rate a s z i j X w := by
  let f (p : History) := Real.exp (rate * (p.centered v / S.B s))
  let D := {p | Between S a s z i j X p ∧ WordEnds a p}
  let E := insert (0:ℝ) (f '' D)
  have hD : D.Finite := word_finite hx hf hs
  have hE : E.Finite := (hD.image f).insert _
  have hn : E.Nonempty := ⟨0,.inl rfl⟩
  have hm := hn.isGreatest_csSup hE
  refine ⟨sSup E,?_,?_⟩
  · rcases hm.1 with he|⟨p,hp,he⟩
    · exact .inl he
    · exact .inr ⟨p,hp.1,he⟩
  · rintro w (he|⟨p,hp,rfl⟩)
    · exact hm.2 (.inl he)
    obtain ⟨q,hq,he,hc⟩ := word_trim hc hv hp
    have hh : f p ≤ f q := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hb.le) hr.le)
    exact hh.trans (hm.2 (.inr ⟨q,⟨hq,he⟩,rfl⟩))

lemma value_exact (hx : RegularAxis X) (hc : Cutting X) (hf : FiniteSearch X)
    (hv : 0 ≤ v) (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s) :
    ∃ w : ℝ, 0 ≤ w ∧ value S v rate a s z i j X = ENNReal.ofReal w ∧
      Moment S v rate a s z i j X w := by
  obtain ⟨w,hw⟩ := word_max (a := a) (z := z) (i := i) (j := j) hx hc hf hv hr hs hb
  refine ⟨w,hw.2 (.inl rfl),le_antisymm ?_ ?_,hw⟩
  · exact iSup_le fun p => iSup_le fun hp =>
      ENNReal.ofReal_le_ofReal (hw.2 (.inr ⟨p,hp,rfl⟩))
  · rcases hw.1 with he|⟨p,hp,rfl⟩
    · rw [he,ENNReal.ofReal_zero]
      exact bot_le
    · unfold value
      exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)

end TetrominoDeposition.Shells.Free
