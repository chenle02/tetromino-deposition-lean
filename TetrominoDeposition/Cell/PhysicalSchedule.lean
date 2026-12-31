/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FiniteReassignmentTarget
public import TetrominoDeposition.Cell.WordLawClosure
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Graphical.Space

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {d : ℤ} {L : ℕ} [NeZero L] {p : Race}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {K : Ω → ℕ} {X : Ω → ℕ → Label L}
lemma blockSites_iff {i : ℤ} : i ∈ blockSites L ↔ 0 ≤ i ∧ i < L := by
  change i ∈ Finset.univ.image (fun j : ZMod L => (j.val : ℤ)) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    have := j.val_lt
    omega
  · rintro ⟨hi,hl⟩
    exact ⟨(i : ZMod L),Finset.mem_univ _, (ZMod.val_intCast _).trans (Int.emod_eq_of_lt hi hl)⟩

lemma return_schedule {n : Counts} {t : Time} {J : List Key}
    (h : schedule (shift d n) (blockSites L) 0 t J) :
    schedule n (Finset.Ico d (d+L)) 0 t (J.map (bitShift d)) := by
  constructor
  · rintro ⟨i,k⟩
    simp only [List.mem_map,h.1,blockSites_iff,Finset.mem_Ico,shift,bitShift]
    constructor
    · rintro ⟨⟨f,j⟩,⟨h₁,h₂,h₃⟩,he⟩
      cases he
      exact ⟨by omega,h₂,h₃⟩
    · rintro ⟨hi,h₁,h₂⟩
      refine ⟨(i-d,k),⟨by omega,?_⟩,by simp⟩
      simpa using And.intro h₁ h₂
  · rw [List.pairwise_map]
    exact h.2

lemma raw_schedule {n : Counts} (hn : regular n) (d : ℤ) (L : ℕ) [NeZero L]
    (B : Bits) (t : Time) : readsOn d (d+L) n B t (raw d L n B t) := by
  refine ⟨_,return_schedule (d:=d) (scheduleAt_spec L (regular_shift hn d) t),?_⟩
  simp only [letters,scheduleAt,bitShift,raw,segment,locateLabel,
    List.map_reverse,List.map_map,comp_def,labelStream,keyAt,chosen,combined]
  simp only [add_comm d]

end Competition

end TetrominoDeposition.Cell
