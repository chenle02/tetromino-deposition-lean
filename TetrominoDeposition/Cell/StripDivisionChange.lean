/-
Le Chen. Independent replacement at the two lengths. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionTarget
public import TetrominoDeposition.Cell.StripVisitsClosure
public import TetrominoDeposition.Cell.NestedTape

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {T a l : Time} {b : Bool} {u m z q B R π D S C : ℝ}

lemma independent (hc : MarkedClocks α ρ frames flags)
    (h : childChanges ρ α T a l u b m z q B R π D S) :
    let F := recordScore T u
    let G := rampTail b m z q ∘ F
    (ρ.prod ρ).real {p | B < |replacementDiff tape F a l p|} ≤ R^(-(10000:ℝ))*π ∧
    excessMoments (ρ.prod ρ) (replacementDiff tape G a l) B R π D S ∧
    freshEnergy ρ tape G a l ≤ D*π*B^2 := by
  intro F G
  let J := fun p : Film × Film => refresh a l p.1 p.2
  have hj := pull_marked hc (refresh_mp hc a l)
  have hx := h (frames ∘ J) (flags ∘ J) hj
  simp only [comp_apply,← tape_eq] at hx
  have he (p : Film × Film) :
      clipRecord 0 a (tape p.1) = clipRecord 0 a (tape (J p)) ∧
      clipRecord (a+l) (T-(a+l)) (tape p.1) =
        clipRecord (a+l) (T-(a+l)) (tape (J p)) := by
    simp only [← excerpt_eq,excerpt,late_zero,J,refresh_early,refresh_late,and_self]
  have hh := hx (.of_forall he)
  exact ⟨hh.1.1,hh.2⟩

omit [IsProbabilityMeasure ρ] in
lemma enlarge (hd : D ≤ C) (hr : 1 ≤ R) (hp : 0 ≤ π) (hs : 0 ≤ S)
    (h : childChanges ρ α T a l u b m z q B R π D S) :
    childChanges ρ α T a l u b m z q B R π C S := by
  let P := ρ.prod ρ
  intro N M hc E' F' he
  obtain ⟨hf,hg,hh⟩ := h N M hc he
  have lift (Y : Film × Film → ℝ) (hy : excessMoments P Y B R π D S) :
      excessMoments P Y B R π C S := by
    refine ⟨hy.1,hy.2.1.trans ?_,hy.2.2.trans ?_⟩ <;> gcongr
  refine ⟨lift _ hf,lift _ hg,hh.trans ?_⟩
  gcongr

end StripDivision

end TetrominoDeposition.Cell
