/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.VelocityRunTarget
public import TetrominoDeposition.Cell.SimultaneousPay
public import TetrominoDeposition.Cell.ScorePowerTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

def linkError (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ) (u d : Time)
    (y : ℤ) (w : ℝ) (ω : Ω) :=
  laterValue (N ω) (marks (M ω)) u d y w - (d:ℝ)*v w

def linkBad (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ) (u d : Time)
    (y : ℤ) (e : ℝ) (U : Finset ℝ) :=
  ⋃ w ∈ U, {ω | e < |linkError N M v u d y w ω|}

def LinkTail (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (V e B D : ℝ) :=
  ∀ d : Time, 1 ≤ (d:ℝ) → (d:ℝ) ≤ B → ∀ w : ℝ, |w| ≤ V+1 →
    ∀ y : ℤ, P.real {ω | e < |scoreError P N M d w y ω|} ≤ D

lemma link_tests (hc : MarkedClocks α P N M) (hf : LinkTail P N M V e B D)
    (hd : 1 ≤ (d:ℝ)) (hB : (d:ℝ) ≤ B) (u : Time) (y : ℤ)
    {U : Finset ℝ} (hu : ∀ w ∈ U, |w| ≤ V+1) :
    P.real (linkBad N M (velocity P N (marks ∘ M)) u d y e U) ≤ U.card*D := by
  let v := velocity P N (marks ∘ M)
  unfold linkBad
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun w hw => ?_
  have hm : MeasurableSet {z : ℝ | e < |z - (d:ℝ)*v w|} :=
    measurableSet_lt measurable_const (show Measurable (fun z : ℝ => |z - (d:ℝ)*v w|) by fun_prop)
  have he := (later_distribution hc u d y w).measure_mem_eq hm
  refine le_trans (le_of_eq ?_) (hf d hd hB w (hu w hw) y)
  exact congrArg ENNReal.toReal he

omit [MeasurableSpace Ω] in
lemma passed_link {ω : Ω} {U : Finset ℝ} (hs : ω ∉ linkBad N M v u d y e U)
    (hw : w ∈ U) : |linkError N M v u d y w ω| ≤ e :=
  le_of_not_gt fun h => hs (mem_biUnion hw h)

end Chord

end TetrominoDeposition.Cell
