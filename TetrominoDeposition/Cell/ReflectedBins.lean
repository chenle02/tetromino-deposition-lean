module

public import TetrominoDeposition.Cell.AtomProduct
public import Mathlib.Order.Interval.Set.Disjoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {ι : Type} (g : Bins ι) (a : Time)

def Bins.clipped : Bins ι where
  tag := g.tag
  lo i := min (g.lo i) a
  hi i := min (g.hi i) a
  le i := min_le_min (g.le i) le_rfl
  apart i j hij htag := by
    have h := Ioc_disjoint_Ioc.mp (g.apart i j hij htag)
    have hm : Monotone (fun x => min x a) := fun _ _ h => min_le_min h le_rfl
    rw [Ioc_disjoint_Ioc, ← hm.map_min, ← hm.map_max]
    exact hm h

def Bins.reflected : Bins ι where
  tag := g.tag
  lo i := a - g.hi i
  hi i := a - g.lo i
  le i := tsub_le_tsub_left (g.le i) _
  apart i j hij htag := by
    have h := Ioc_disjoint_Ioc.mp (g.apart i j hij htag)
    have hm : Antitone (fun x => a - x) := fun _ _ h => tsub_le_tsub_left h _
    rw [Ioc_disjoint_Ioc, ← hm.map_max, ← hm.map_min]
    exact hm h

lemma reflected_length {x y : Time} (h : x ≤ y) :
    (a - x) - (a - y) = min y a - min x a := by
  rcases le_total y a with hy|hy
  · rw [min_eq_left hy,min_eq_left (h.trans hy)]
    exact tsub_tsub_tsub_cancel_left hy
  rw [min_eq_right hy,tsub_eq_zero_of_le hy, tsub_zero]
  rcases le_total x a with hx|hx
  · rw [min_eq_left hx]
  · rw [min_eq_right hx,tsub_self,tsub_eq_zero_of_le hx]

end TetrominoDeposition.Cell
