/-
Le Chen. P:sh-chord A4c. Replacing one interval independently. Book, Chapters 14 and 20.
Adapted from Cell/StripDivisionChange.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Joint
public import TetrominoDeposition.Sh.Chord.MedianIteration.ClosingTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (recordScore rampTail replacementDiff freshEnergy excessMoments clipRecord)

namespace Marked

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

open MarkReplace (refresh refresh_mp excerpt_eq excerpt late_zero refresh_early refresh_late)

variable [IsProbabilityMeasure μ] {T a l : Time} {b : Bool} {u m z q B R π D S C : ℝ}

lemma independent (hc : Inputs μ ρ frames flags)
    (h : childChanges ρ μ T a l u b m z q B R π D S) :
    let F := recordScore T u
    let G := rampTail b m z q ∘ F
    (ρ.prod ρ).real {p | B < |replacementDiff tape F a l p|} ≤ R^(-(10000:ℝ))*π ∧
    excessMoments (ρ.prod ρ) (replacementDiff tape G a l) B R π D S ∧
    freshEnergy ρ tape G a l ≤ D*π*B^2 := by
  intro F G
  let J := fun p : Film × Film => refresh a l p.1 p.2
  have := law_instance ρ
  have hj : Inputs μ (ρ.prod ρ) (frames ∘ J) (flags ∘ J) :=
    Median.pullInputs hc (refresh_mp hc a l)
  have hx := h (frames ∘ J) (flags ∘ J) hj
  have he (p : Film × Film) :
      clipRecord 0 a (tape p.1) = clipRecord 0 a (tape (J p)) ∧
      clipRecord (a+l) (T-(a+l)) (tape p.1) =
        clipRecord (a+l) (T-(a+l)) (tape (J p)) := by
    have aux (f g : MarkReplace.Film) :
        clipRecord 0 a (MarkReplace.tape f) =
          clipRecord 0 a (MarkReplace.tape (refresh a l f g)) ∧
        clipRecord (a+l) (T-(a+l)) (MarkReplace.tape f) =
          clipRecord (a+l) (T-(a+l)) (MarkReplace.tape (refresh a l f g)) := by
      simp only [← excerpt_eq,excerpt,late_zero,refresh_early,refresh_late,and_self]
    exact aux p.1 p.2
  have hh := hx (.of_forall he)
  exact ⟨hh.1.1,hh.2⟩

omit [IsProbabilityMeasure ρ] in
lemma enlarge (hd : D ≤ C) (hr : 1 ≤ R) (hp : 0 ≤ π) (hs : 0 ≤ S)
    (h : childChanges ρ μ T a l u b m z q B R π D S) :
    childChanges ρ μ T a l u b m z q B R π C S := by
  let P := ρ.prod ρ
  intro N M hc E' F' he
  obtain ⟨hf,hg,hh⟩ := h N M hc he
  have lift (Y : Film × Film → ℝ) (hy : excessMoments P Y B R π D S) :
      excessMoments P Y B R π C S := by
    refine ⟨hy.1,hy.2.1.trans ?_,hy.2.2.trans ?_⟩ <;> gcongr
  refine ⟨lift _ hf,lift _ hg,hh.trans ?_⟩
  gcongr

end Marked

end TetrominoDeposition.Sh.Link
