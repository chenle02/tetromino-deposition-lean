/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.RestartTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {a s t : Time} {n : Counts} {b : Marks} {i x y q : ℤ}
  {g : Mark} {w : Set Time} {cs : List ℤ}

open scoped Topology

def spent (a : Time) (n : Counts) : Counts := fun i t => n i (min t a)

def elapsed (a : Time) (n : Counts) : Counts :=
  fun i t => n i (a+t) - n i a

lemma spent_meas (a : Time) : Measurable (spent a) := by unfold spent; fun_prop

lemma elapsed_meas (a : Time) : Measurable (elapsed a) := by unfold elapsed; fun_prop

lemma add_tends_left (a t : Time) : Tendsto (fun r => a+r) (𝓝[<] t) (𝓝[<] (a+t)) := by
  have h : Continuous (fun r : Time => a+r) := by fun_prop
  exact h.continuousWithinAt.tendsto_nhdsWithin (fun _ hr => add_lt_add_right hr a)

lemma elapsed_mono (h : regular n) (a : Time) (i : ℤ) : Monotone (elapsed a n i) :=
  fun _ _ hst => Nat.sub_le_sub_right ((h i).2.1 (add_le_add_right hst a)) _

lemma elapsed_cadlag (h : regular n) (a : Time) (i : ℤ) : IsCadlag (elapsed a n i) := by
  suffices hc : IsCadlag (fun t => n i (a+t)) from
    hc.continuous_comp (g := fun k => k - n i a) continuous_of_discreteTopology
  have ha : Continuous (fun r : Time => a+r) := by fun_prop
  exact ⟨fun t => ((h i).2.2.1.isRightContinuous (a+t)).comp
        (f := fun r => a+r) ha.continuousWithinAt (fun _ hr => add_lt_add_right hr a),
    fun t => ⟨_, ((h i).2.1.tendsto_leftLim (a+t)).comp (add_tends_left a t)⟩⟩

lemma elapsed_left (h : regular n) (ht : 0 < t) (a : Time) (i : ℤ) :
    n i a + leftLim (elapsed a n i) t = leftLim (n i) (a+t) := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have he : leftLim (elapsed a n i) t = leftLim (n i) (a+t) - n i a :=
    leftLim_eq_of_tendsto
      ((continuous_of_discreteTopology (f := fun k => k - n i a) |>.tendsto _).comp
        (((h i).2.1.tendsto_leftLim (a+t)).comp (add_tends_left a t)))
  rw [he,Nat.add_sub_of_le ((h i).2.1.le_leftLim (lt_add_of_pos_right a ht))]

end TetrominoDeposition.Cell
