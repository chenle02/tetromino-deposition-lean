/-
Le Chen. Trimmed successes are represented by a countable family. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.ReadWinner

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Diameter (Occurrence checked_iff readHistory_iff)
open Interior (certTimes)

variable {X : AxisZ} {p : History} {v a b r x y : ℝ}

lemma cert_stamp (hX : RegularAxis X) (hp : p.Valid X none) {t : ℝ}
    (ht : t ∈ certTimes p) : ∃ j : Occurrence, j.stamp X = t := by
  obtain ⟨d,hd,rfl⟩ := ht
  obtain ⟨_,j,_,he,_⟩ := ((checked_iff hX).mpr hp).2.2.2.2.1 d hd
  exact ⟨j,congrArg time he.symm⟩

lemma tight_segment (hX : RegularAxis X) (hp : p.Valid X none) (ht : Tight p) :
    ∃ i, freeSegment i X = p := by
  obtain ⟨l,u,hl,hu,hf,hs⟩ := ht
  obtain ⟨j,rfl⟩ := cert_stamp hX hp hl
  obtain ⟨k,rfl⟩ := cert_stamp hX hp hu
  have ha : p.Across X none (before (j.stamp X)) (after (k.stamp X)) := ⟨hp,hf,hs⟩
  obtain ⟨s,_,he⟩ := (readHistory_iff hX).mp ha
  exact ⟨(j,k,s),he⟩

lemma segmentSet_of_success (hX : RegularAxis X) (hv : 0 ≤ v) (hx : 0 < x)
    (hp : Success v a b r x y X p) :
    ∃ i, X ∈ segmentSet v a b r x y i ∧ (freeSegment i X).steps = p.steps := by
  obtain ⟨q,hq,ht,he⟩ := trim_success hv hx hp
  obtain ⟨i,rfl⟩ := tight_segment hX hq.1 ht
  exact ⟨i,(segmentSet_iff hX).mpr hq,he⟩

end TetrominoDeposition.Shells.Transfers
