/-
Le Chen. Ordinary words and integrability of both readings. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitRest.Proposals
public import TetrominoDeposition.Ring.SplitMean.Closure
public import TetrominoDeposition.Ring.ConfinedLaw.Events
public import TetrominoDeposition.Ring.Lift.Proposals

import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring.SplitRest

open Graphical Confined Lift Crossing Exterior TwoChances ExteriorModel
open scoped Classical

variable {L : ℕ} [NeZero L] {n : Counts}

open ArcGain MeasureTheory
attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {K : Ω → Cell.Bits}

lemma output_length (w : List (Letter (2*L))) (e : Bool) :
    (w.flatMap (output L e)).length ≤ 2 * w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ht : (output L e a).length ≤ 2 := by
      unfold output pick emit
      split_ifs <;> simp
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

lemma score_integrable (hm : MarkedClocks α P N K) (hL : 6 ≤ L)
    (f g : Surface (2*L)) (r : Time) (e : Bool) :
    Integrable (fun ω => top f g ((word (2*L) (N ω) (K ω) r).flatMap (output L e))) P := by
  have hw := (window_prefix_meas (2*L) r).comp (hm.1.1.prodMk hm.2.1)
  let F := fun w : List (Letter (2*L)) => top f g (w.flatMap (output L e))
  have hm' := (measurable_of_countable F).comp hw
  have hk := (colourRanks_law (2*L) hm).1
  have hi := (poisson_memLp hk.eval (total_law (2*L) hm.1 r)).integrable one_le_two
  let c := |f 0 + g 0| + |peak f + peak g|
  refine ((integrable_const c).add (hi.const_mul 8)).mono' hm'.aestronglyMeasurable ?_
  filter_upwards with ω
  let w := word (2*L) (N ω) (K ω) r
  have hl : ((w.flatMap (output L e)).length : ℝ) ≤
      2 * (total (sites (2*L) (N ω)) r : ℝ) := by
    exact_mod_cast (show (w.flatMap (output L e)).length ≤
      2 * total (sites (2*L) (N ω)) r by simpa [w, word] using output_length w e)
  obtain ⟨lo,up⟩ := SplitMean.top_bounds
    (SplitMean.fits (show 3 ≤ L by omega) (w.flatMap (output L e))) f g
  change ‖top f g (w.flatMap (output L e))‖ ≤ c + 8 * (total (sites (2*L) (N ω)) r : ℝ)
  rw [Real.norm_eq_abs, abs_le]
  unfold c
  constructor
  · linarith only [lo, neg_abs_le (f 0 + g 0), abs_nonneg (peak f + peak g),
      Nat.cast_nonneg (α := ℝ) (total (sites (2*L) (N ω)) r)]
  · linarith only [up, hl, le_abs_self (peak f + peak g), abs_nonneg (f 0 + g 0)]

lemma full_word (n : Counts) (k : Cell.Bits) (r : Time) :
    pairedWord univ r [] n (fun _ => true) (rowsFor (2*L) true k) = word (2*L) n k r := by
  rw [batch_eq, private_batch]
  rfl

end TetrominoDeposition.Ring.SplitRest
