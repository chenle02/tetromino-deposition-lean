/-
Le Chen. Representation of strict exceedance on every regular record. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.TailValue
public import TetrominoDeposition.Shells.Selected.TraceStrip

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Free

open MeasureTheory
open scoped ENNReal

open Cell (AxisZ)
open Variables (Scales)
open Diameter (readHistory_iff readHistory_valid)
open Interior (scriptBand cyl_confines_iff)

namespace Tail

variable {S : Scales} {v rate a s : ℝ} {z i j : ℤ} {J : Set ℤ} {X : AxisZ} {t : ℝ≥0∞}

lemma clipped_iff (hx : RegularAxis X) :
    t < clipped S v rate a s z i j J X ↔
    ∃ p, Candidate S a s z i j X p ∧ p.Confined none J ∧ t < weight S v rate s p := by
  rw [lt_clipped]
  constructor
  · rintro ⟨l,u,k,⟨hlu,hk,hi,hj,hp⟩,hw⟩
    have ha := readHistory_valid hx hk
    refine ⟨scriptBand l u k X,⟨?_,l,l.2,u,u.2,hlu,rfl,rfl⟩,
      (cyl_confines_iff hx ha).mpr hp,hw⟩
    exact ⟨ha.1,Selected.before_mono l.2.1.1,Selected.after_mono u.2.1.2,hi,hj⟩
  · rintro ⟨p,⟨⟨hp,_,_,hi,hj⟩,l,hl,u,hu,hlu,hf,he⟩,hpJ,hw⟩
    have ha : p.Across X none (before l) (after u) := ⟨hp,hf,he⟩
    have hprobe := (cyl_confines_iff hx ha).mp hpJ
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hx).mp ha
    exact ⟨⟨l,hl⟩,⟨u,hu⟩,k,⟨hlu,hk,hi,hj,hprobe⟩,hw⟩

end Tail

end TetrominoDeposition.Shells.Free
