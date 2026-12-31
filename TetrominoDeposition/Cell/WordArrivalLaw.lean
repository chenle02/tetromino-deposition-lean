/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.VisitStair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

lemma visit_probability (h : MarkedClocks α P N B) (hst : s ≤ t)
    (k : ℕ) (f : ℕ → ℤ) :
    P.real (orderEvent N B s k f t) =
      (poissonMeasure (fraction α*(t-s))).real (Ici k) := by
  have hl : HasLaw (fun ω => stream true (N ω) (B ω) 0 t - stream true (N ω) (B ω) 0 s)
      (poissonMeasure (fraction α * (t-s))) P := stream_law h 0 true hst
  rw [measureReal_def,measureReal_def,stair_mass h s t k f (fun _ => 0),← hl.map_eq,
    Measure.map_apply_of_aemeasurable hl.aemeasurable measurableSet_Ici]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [regular_ae h.1] with ω hw
  exact stair_constant (X:=clocksOf N B ω) ((decomposition _ hw (B ω)).2 true).1 s t 0 k

def finished (N : Ω → Counts) (B : Ω → Bits) (s t : Time) (y : ℤ) (k : ℕ) (l : List ℤ) :=
  orderEvent N B s k (tracedSites l y) t \ orderEvent N B s (k+1) (tracedSites l y) t

omit [IsProbabilityMeasure P] in
lemma finished_meas (h : MarkedClocks α P N B) (s t : Time) (y : ℤ) (k : ℕ) (l : List ℤ) :
    MeasurableSet (finished N B s t y k l) :=
  (orderEvent_meas h _ _ _ _).diff (orderEvent_meas h _ _ _ _)

lemma finished_mass (h : MarkedClocks α P N B) (hst : s ≤ t) (y : ℤ) (k : ℕ) (l : List ℤ) :
    P.real (finished N B s t y k l) =
      (poissonMeasure (fraction α*(t-s))).real {k} := by
  unfold finished
  rw [measureReal_sdiff (fun _ he => stair_drop he) (orderEvent_meas h _ _ _ _),
    visit_probability h hst,visit_probability h hst,
    ← measureReal_sdiff (Ici_subset_Ici.mpr (Nat.le_succ k)) measurableSet_Ici]
  have he : Ici k \ Ici (k+1) = {k} := by ext j; simp; omega
  rw [he]

end TetrominoDeposition.Cell
