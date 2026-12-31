/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.CombineSections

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
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable (hc : MarkedClocks α ρ frames flags)

def preserveChild (t s h l : Time) (p : Film × Film) :=
  refresh t s p.1 (refresh h l p.2 (late (t+h) p.1))

include hc in
lemma preserveChild_mp (t h l d : Time) :
    MeasurePreserving (preserveChild t (h+l+d) h l) (ρ.prod ρ) ρ := by
  refine mp_of_first ((MeasurePreserving.id ρ).prod (attach_mp hc (h+l))) ?_ ?_
  · exact (refresh_mp hc t (h+l+d)).measurable.comp
      (measurable_fst.prodMk ((refresh_mp hc h l).measurable.comp
        (measurable_snd.prodMk ((late_meas (t+h)).comp measurable_fst))))
  convert twice_mp hc t h (t+h+l) d using 1
  funext p
  exact refresh_keep t h l d p.1 p.2.1 p.2.2

lemma keep_ae (t h l d : Time) (X : FilmL ρ) :
    ⇑(projectPiece hc t h (projectPiece hc (t+h+l) d X)) =ᵐ[ρ]
      (fun f => ∫ g, X (preserveChild t (h+l+d) h l (f,g)) ∂ρ) :=
  nested_collapse hc (preserveChild_mp hc t h l d) X
    (l:=h+l) (fun f g v => (refresh_keep t h l d f g v).symm)

end Chord

end TetrominoDeposition.Cell
