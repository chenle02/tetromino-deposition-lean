/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceGainTarget
public import TetrominoDeposition.Cell.WordDualityClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology

variable {n : Counts} {Y : Pair} {h : Profile ℝ} {p : Race}
  {i j y d : ℤ} {u a b r : ℝ} {t : Time} {B : Bits} {J : List Key}
  {Λ Γ : Finset ℤ} {w W : List Letter}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
lemma pair_projection (p : Pair) (w : List Letter) :
    applyPair p w =
      ⟨w.foldl (fun Z z => spread Z z.1 z.2) p.left,
       w.foldl (fun Z z => spread Z z.1 z.2) p.right⟩ := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih => exact ih (act p z.1 z.2)

lemma pair_entries (y : ℤ) (a : ℝ) (w : List Letter) :
    applyPair (start y a) w = ⟨search 0 0 w,search y a w⟩ := by
  rw [pair_projection]
  rfl

lemma eval_sub {Z : Board} {v : ℝ} (hZ : evaluates Z h v) (r : ℝ) :
    evaluates Z (fun i => h i - r) (v-r) := by
  obtain ⟨⟨j,hj⟩,hu⟩ := hZ
  constructor
  · refine ⟨j,?_⟩
    simp only [sub_eq_add_neg,WithBot.coe_add,← add_assoc,hj]
  · rintro _ ⟨i,rfl⟩
    simp only [sub_eq_add_neg,WithBot.coe_add,← add_assoc]
    exact add_le_add (hu ⟨i,rfl⟩) le_rfl

lemma eval_join {Z W : Board} {f : Profile ℝ}
    (hZ : evaluates Z h a) (hW : evaluates W f b) :
    IsGreatest (range fun i => max (Z i + (h i : Value)) (W i + (f i : Value)))
      ((max a b : ℝ) : Value) := by
  obtain ⟨⟨j,hj⟩,hu⟩ := hZ
  obtain ⟨⟨k,hk⟩,hv⟩ := hW
  have hm (i : ℤ) : max (Z i + (h i : Value)) (W i + (f i : Value)) ≤ ((max a b : ℝ) : Value) :=
    max_le ((hu ⟨i,rfl⟩).trans (WithBot.coe_le_coe.mpr (le_max_left _ _)))
      ((hv ⟨i,rfl⟩).trans (WithBot.coe_le_coe.mpr (le_max_right _ _)))
  refine ⟨?_,by rintro _ ⟨i,rfl⟩; exact hm i⟩
  rcases max_choice a b with ha|hb
  · refine ⟨j, le_antisymm (hm j) ?_⟩
    rw [ha,← hj]
    exact le_max_left _ _
  · refine ⟨k, le_antisymm (hm k) ?_⟩
    rw [hb,← hk]
    exact le_max_right _ _

end Competition

end TetrominoDeposition.Cell
