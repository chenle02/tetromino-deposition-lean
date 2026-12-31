/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.IncomingChoice
public import TetrominoDeposition.Cell.SliceTimes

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
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

def excessSet (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ) (l : Time) (y : ℤ) (h p : ℝ) :=
  {ω | share*h < |laterValue (N ω) (marks (M ω)) (remainingPart l) (takenPart l) y p -
    share*l*v p|}

lemma excess_prob (hc : MarkedClocks α P N M) (l : Time) (y : ℤ) (h p : ℝ) :
    let v := velocity P N (marks ∘ M)
    P.real (excessSet N M v l y h p) =
      P.real {ω | share*h < |scoreError P N M (takenPart l) p y ω|} := by
  intro v
  have hm : MeasurableSet {z : ℝ | share*h < |z - (takenPart l:ℝ)*v p|} :=
    measurableSet_lt measurable_const (show Measurable (fun z : ℝ => |z - (takenPart l:ℝ)*v p|) by fun_prop)
  have he := (later_distribution hc (remainingPart l) (takenPart l) y p).measure_mem_eq hm
  simpa only [measureReal_def,excessSet,scoreError,preimage,mem_ofPred_eq,taken_real,v,comp_apply] using
    congrArg ENNReal.toReal he

lemma excess_bound (hc : MarkedClocks α P N M) (hk : H.K ∈ usable P N M H a q)
    (hl : 1000 ≤ (l:ℝ)) (hp : |p| < a)
    (hh : 0 < h) (y : ℤ) :
    let v := velocity P N (marks ∘ M)
    P.real (excessSet N M v l y h p) ≤
      (envelope H v a p (share*l) (share*h)/(share*h))^q := by
  intro v
  rw [excess_prob hc]
  have hb := hk.2 (takenPart l) (taken_long hl) p hp y _ (mul_pos share_pos hh)
  rw [taken_real] at hb
  exact hb

end Chord

end TetrominoDeposition.Cell
