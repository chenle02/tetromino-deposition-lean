/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ParentSum
public import TetrominoDeposition.Cell.FilmSlide
public import TetrominoDeposition.Cell.PriorityExtend
public import TetrominoDeposition.Cell.FilmModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

lemma outside_slide (t s T : Time) (k : ℤ) (f : Film) :
    clipRecord 0 t (tape f) = clipRecord 0 t (tape (slide t s k f)) ∧
    clipRecord (t+s) (T-(t+s)) (tape f) =
      clipRecord (t+s) (T-(t+s)) (tape (slide t s k f)) := by
  simp only [← excerpt_eq,excerpt,late_zero,slide_early,slide_late,and_self]

lemma slide_copy (hc : MarkedClocks α P N M) (t s T : Time) (k : ℤ) :
    let D := fun ω => (N ω,marks (M ω))
    ∃ (N' : Ω → Counts) (M' : Ω → Bits), MarkedClocks α P N' M' ∧
      let D' := fun ω => (N' ω,marks (M' ω))
      (∀ᵐ ω ∂P, clipRecord 0 t (D ω) = clipRecord 0 t (D' ω) ∧
        clipRecord (t+s) (T-(t+s)) (D ω) = clipRecord (t+s) (T-(t+s)) (D' ω)) ∧
        (∀ᵐ ω ∂P, D' ω = slideRecord t s k (D ω)) := by
  intro D
  obtain ⟨ρ,hρ,hr,J,hj,hj'⟩ := build_model hc
  have h := pull_marked hr ((slide_mp hr t s k).comp hj)
  refine ⟨_,_,h,?_⟩
  intro D'
  have he (ω : Ω) : D' ω = tape (slide t s k (J ω)) := (tape_eq _).symm
  constructor
  · filter_upwards [hj'] with ω hw
    change tape (J ω) = D ω at hw
    rw [he,← hw]
    exact outside_slide t s T k (J ω)
  filter_upwards [hj'] with ω hw
  change tape (J ω) = D ω at hw
  rw [he,← hw,slide_eq]

variable {N' : Ω → Counts} {M' : Ω → Bits}

lemma record_law (hc : MarkedClocks α P N M) (hc' : MarkedClocks α P N' M')
    (T : Time) (w : ℝ) :
    IdentDistrib (recordScore T w ∘ fun ω => (N' ω,marks (M' ω)))
      (recordScore T w ∘ fun ω => (N ω,marks (M ω))) P P := by
  obtain ⟨ρ,hρ,hr,_⟩ := build_model hc
  exact (gain_equiv hc' hr T w 0).trans (gain_equiv hc hr T w 0).symm

end Chord

end TetrominoDeposition.Cell
