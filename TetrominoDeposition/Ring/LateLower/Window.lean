/-
Le Chen. Poisson slice lengths and integrability of the two readouts. Book L:rc-late, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Target
public import TetrominoDeposition.Ring.BlockReplace.Target
public import TetrominoDeposition.Ring.ConditionalReturn.Interval
public import TetrominoDeposition.Ring.PoissonBounds
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Late

open Graphical Lift Returns
attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

def window (L : ℕ) [NeZero L] (N : Ω → Counts) (M : Ω → Cell.Bits) (t u : Time) :=
  fun ω => sliceWord L (N ω) (M ω) t u

def output (z : Option (ZMod L)) (N : Ω → Counts) (M : Ω → Cell.Bits) (t u : Time) :=
  fun ω => BlockReplace.readout z (run (window L N M t u ω) 0)

/-- At either outside interval in 5I this gives an integrable length.
Repeated cuts are allowed, with Poisson parameter zero. -/
lemma length_two (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M) {t u : Time} (htu : t ≤ u) :
    MemLp (fun ω => ((window L N M t u ω).length : ℝ)) 2 P := by
  have mk := (total_meas L).comp ((sites_meas L).comp hm.1.1)
  have mo : Measurable (fun ω => total (sites L (N ω)) u - total (sites L (N ω)) t) :=
    mk.eval.sub mk.eval
  simpa only [window,sliceWord,word,List.length_drop,List.length_map,List.length_range] using
    poisson_memLp mo (total_increment_law L hm.1 htu)

omit [IsProbabilityMeasure P] in
lemma profile_meas (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M) (t u : Time) :
    Measurable (fun ω => run (window L N M t u ω) 0) :=
  (measurable_of_countable (fun w : List (Letter L) => run w 0)).comp (slice_meas L hm t u)

private lemma output_bound (z : Option (ZMod L)) {w : List (Letter L)} (hw : Fits w) :
    |BlockReplace.readout z (run w 0)| ≤ 4*(w.length:ℝ) := by
  cases z with
  | some i =>
    change |run w 0 i| ≤ _
    rw [abs_of_nonneg (show 0 ≤ run w 0 i from run_grows hw 0 i)]
    exact run_bound hw i
  | none =>
    change |mean (run w 0)| ≤ _
    have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have hn : 0 ≤ mean (run w 0) :=
      div_nonneg (Finset.sum_nonneg fun i _ => run_grows hw 0 i) hl.le
    rw [abs_of_nonneg hn,mean,div_le_iff₀ hl]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => run_bound hw i)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_comm]

lemma output_two (hm : MarkedClocks α P N M) (hL : 3 ≤ L) {t u : Time}
    (htu : t ≤ u) (z : Option (ZMod L)) : MemLp (output z N M t u) 2 P := by
  have mo : Measurable (output z N M t u) :=
    (measurable_of_countable (fun w : List (Letter L) => BlockReplace.readout z (run w 0))).comp
      (slice_meas L hm t u)
  refine ((length_two L hm htu).const_mul 4).mono' mo.aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact output_bound z (window_fits hL (N ω) (M ω) t u)

end TetrominoDeposition.Ring.Late
