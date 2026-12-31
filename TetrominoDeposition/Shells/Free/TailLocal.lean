/-
Le Chen. Preservation inside a box and monotonicity under a new marked launch. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.TailCandidate
public import TetrominoDeposition.Shells.Selected.StayInsert

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Free

open MeasureTheory
open scoped ENNReal

open Cell (AxisZ)
open Variables (Scales)
open Diameter (Region)
open Interior (cyl_persist time_mono)

namespace Tail

variable {S : Scales} {v rate a s : ℝ} {z i j : ℤ} {J : Set ℤ} {X Y : AxisZ}

lemma clipped_persist (hx : RegularAxis X) (hy : RegularAxis Y)
    (he : ∀ t ∈ Icc a (a+s), ∀ u : Cell.Tag, u.1 ∈ J →
      (Launch X t u ↔ Launch Y t u)) :
    clipped S v rate a s z i j J X ≤ clipped S v rate a s z i j J Y := by
  apply le_of_not_gt
  intro ht
  obtain ⟨p,⟨⟨hp,hf,hl,hi,hj⟩,hcuts⟩,hJ,hw⟩ := (clipped_iff hx).mp ht
  have hy' : p.Across Y none p.first p.last := by
    apply cyl_persist (show p.Across X none p.first p.last from ⟨hp,rfl,rfl⟩) hJ
    intro t ht
    exact he t ⟨(time_mono hf).trans ht.1,ht.2.trans (time_mono hl)⟩
  exact (lt_irrefl _ ((clipped_iff hy).mpr
    ⟨p,⟨⟨hy'.1,hf,hl,hi,hj⟩,hcuts⟩,hJ,hw⟩))

lemma clipped_local (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (J : Set ℤ) :
    (Region.mk a (a+s) J).Local (clipped S v rate a s z i j J) := by
  intro X Y hx hy he
  exact le_antisymm (clipped_persist hx hy he)
    (clipped_persist hy hx (fun t ht u hu => (he t ht u hu).symm))

lemma clipped_increasing (hc : ∀ X, RegularAxis X → Cutting X)
    (hr : 0 < rate) (hb : 0 < S.B s) (v a : ℝ) (z i j : ℤ) (J : Set ℤ)
    (t : ℝ≥0∞) (D : Region) :
    D.Increasing {X | t < clipped S v rate a s z i j J X} := by
  intro X Y hx hy u _ b _ hu hnew ht
  obtain ⟨p,⟨⟨hp,hf,hl,hi,hj⟩,l,hl',r,hr',hlt,h₁,h₂⟩,hJ,hw⟩ := (clipped_iff hx).mp ht
  have h : p.Across X none p.first p.last := ⟨hp,rfl,rfl⟩
  obtain ⟨q,hq,he,hg,hreward,hs⟩ := Selected.stay_insert (hc X hx) (hc Y hy) hu hnew h
  refine (clipped_iff hy).mpr ⟨q,⟨⟨hq.1,hf.trans_eq hq.2.1.symm,hq.2.2.trans_le hl,
    he.symm ▸ hi,hg.symm ▸ hj⟩,l,hl',r,hr',hlt,hq.2.1.trans h₁,hq.2.2.trans h₂⟩,?_,?_⟩
  · intro c hq'
    have hp' : p.On none c := ⟨hq'.1,by rw [← hq.2.1,← hq.2.2]; exact hq'.2⟩
    rw [hs c hp'.1 hp'.2]
    exact hJ c hp'
  · refine hw.trans_le (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hb.le) hr.le)))
    rw [History.centered,History.centered,History.duration,History.duration,hq.2.1,hq.2.2]
    exact sub_le_sub (Int.cast_le.mpr hreward) le_rfl

end Tail

end TetrominoDeposition.Shells.Free
