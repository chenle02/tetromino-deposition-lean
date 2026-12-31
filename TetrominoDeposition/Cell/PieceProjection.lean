/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.PieceSections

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

abbrev FilmL (ρ : Measure Film) := Lp ℝ 2 ρ

def pieceAvg (ρ : Measure Film) (t s : Time) (F : Film → ℝ) (f : Film) :=
  ∫ g, F (refresh t s f g) ∂ρ

def alternate (t s : Time) (p : Film × Film) := refresh t s p.1 p.2

variable (hc : MarkedClocks α ρ frames flags)

include hc in
lemma alternate_mem (t s : Time) (hF : MemLp F 2 ρ) :
    MemLp (F ∘ alternate t s) 2 (ρ.prod ρ) :=
  hF.comp_measurePreserving (refresh_mp hc t s)

include hc in
lemma pieceAvg_mem (t s : Time) (hF : MemLp F 2 ρ) :
    MemLp (pieceAvg ρ t s F) 2 ρ := average_two (alternate_mem hc t s hF)

include hc in
lemma pieceAvg_congr (t s : Time) (he : F =ᵐ[ρ] G) :
    pieceAvg ρ t s F =ᵐ[ρ] pieceAvg ρ t s G :=
  section_congr (Z:=F ∘ alternate t s) (Z':=G ∘ alternate t s)
    ((refresh_mp hc t s).quasiMeasurePreserving.ae he)

def projectPiece (hc : MarkedClocks α ρ frames flags) (t s : Time) (X : FilmL ρ) :
    FilmL ρ := (pieceAvg_mem hc t s (Lp.memLp X)).toLp _

lemma proj_ae (t s : Time) (X : FilmL ρ) :
    ⇑(projectPiece hc t s X) =ᵐ[ρ] pieceAvg ρ t s X := MemLp.coeFn_toLp _

lemma proj_origin (t : Time) (X : FilmL ρ) : projectPiece hc t 0 X = X := by
  apply Lp.ext
  refine (proj_ae hc t 0 X).trans ?_
  exact Eventually.of_forall fun f => by simp [pieceAvg,refresh_zero]

end Chord

end TetrominoDeposition.Cell
