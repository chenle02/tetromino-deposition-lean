/-
Le Chen. Peel off the first fresh film. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsCuts
public import TetrominoDeposition.Cell.CombineLaws
public import TetrominoDeposition.Cell.Prepend

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

abbrev sample (ρ : Measure Film) (n : ℕ) := Measure.pi (fun _ : Fin n => ρ)

variable {n : ℕ} {ρ : Measure Film} [IsProbabilityMeasure ρ]

def split (p : Film × (Fin (n+1) → Film)) : (Film × Film) × (Fin n → Film) :=
  ((p.1,p.2 0),fun j => p.2 j.succ)

lemma split_mp (ρ : Measure Film) [IsProbabilityMeasure ρ] (n : ℕ) :
    MeasurePreserving split (ρ.prod (sample ρ (n+1))) ((ρ.prod ρ).prod (sample ρ n)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ρ) 0
  exact (left_assoc ρ ρ (sample ρ n)).comp ((MeasurePreserving.id ρ).prod h)

def advance (X : Film → Film → Film) (p : Film × (Fin (n+1) → Film)) :
    Film × (Fin n → Film) := (X p.1 (p.2 0),fun j => p.2 j.succ)

lemma advance_mp {X : Film → Film → Film}
    (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ) (n : ℕ) :
    MeasurePreserving (advance X) (ρ.prod (sample ρ (n+1))) (ρ.prod (sample ρ n)) :=
  (hx.prod (MeasurePreserving.id _)).comp (split_mp ρ n)

lemma head_mp (ρ : Measure Film) [IsProbabilityMeasure ρ] (n : ℕ) :
    MeasurePreserving (fun p : Film × (Fin (n+1) → Film) => (p.1,p.2 0))
      (ρ.prod (sample ρ (n+1))) (ρ.prod ρ) :=
  (MeasurePreserving.id _).prod (measurePreserving_eval _ 0)

lemma triple_mp (ρ : Measure Film) [IsProbabilityMeasure ρ] (k : Fin n) :
    MeasurePreserving (fun p : Film × (Fin (n+1) → Film) => ((p.1,p.2 0), p.2 k.succ))
      (ρ.prod (sample ρ (n+1))) ((ρ.prod ρ).prod ρ) :=
  ((MeasurePreserving.id _).prod (measurePreserving_eval _ k)).comp (split_mp ρ n)

end StripSiblings

end TetrominoDeposition.Cell
