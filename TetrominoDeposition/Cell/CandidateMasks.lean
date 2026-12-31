/-
Le Chen. Rate-two candidates with independent fair retention. For the fixed-fraction meeting
argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.DoubleDepth
public import TetrominoDeposition.Cell.StreamsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {K : Bits} {i : ℤ} {t s : Time} {w : Set Time} {k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits}

lemma subchain_stream (hn : regular n) (e : Bool)
    (h : chain (stream e n K) s k i w) :
    chain n s k i w := by
  induction k generalizing i w with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hr,c,hc,ht⟩ := h
    exact ⟨u,hu,j,hj,((stream_ring hn K e).mp hr).1,c,hc,ih ht⟩

lemma portion_good (hn : good n) (e : Bool) (K : Bits) : good (portion e n K) := by
  have hm := candidates_good hn
  refine ⟨((decomposition _ hm.1 K).2 e).1,?_⟩
  intro s t hst i
  obtain ⟨k,hk⟩ := hm.2 s t hst i
  exact ⟨k, fun hc => hk (subchain_stream hm.1 e hc)⟩

lemma portion_channel (e : Bool) (n : Counts) (K : Bits) (i : ℤ) (t : Time) :
    portion e n K i t = stream e n K i (2*t) := rfl

omit [IsProbabilityMeasure P] in
lemma portion_meas (h : MarkedClocks unitInterval.half P N B) (e : Bool) :
    Measurable fun ω => portion e (N ω) (B ω) :=
  Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (measurable_pi_apply (2*t)).comp (channel_meas h i e)

end TetrominoDeposition.Cell
