/-
Le Chen. Rate-two candidates with independent fair retention. For the fixed-fraction meeting
argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.CandidateLaw
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {K : Bits} {i : ℤ} {t s : Time} {w : Set Time} {k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits}

lemma portion_clock (h : MarkedClocks unitInterval.half P N B) (e : Bool) :
    RateOne P (fun ω => portion e (N ω) (B ω)) := by
  refine ⟨portion_meas h e,?_,?_,?_,?_⟩
  · filter_upwards [(depth_and_good h.1).2] with ω hn
    intro i
    obtain ⟨hz,hm,hc,_⟩ := (portion_good hn e (B ω)).1 i
    exact ⟨hz,hm,hc⟩
  · exact (portion_array h).precomp (g:=fun i => (i,e))
      (fun _ _ he => congrArg Prod.fst he)
  · intro i k t ht
    exact stream_steps h i e k (fun j => 2 * t j) (double_strict.monotone.comp ht)
  · intro i s t hst
    have he := stream_law h i e (double_strict.monotone hst)
    rw [half_duration] at he
    exact he

theorem candidateClocks : CandidateClocks.{v} := by
  constructor
  · intro n hn
    have hm := candidates_good hn
    exact ⟨hm,fun _ _ => candidates_ring hn.1,fun K =>
      ⟨(decomposition _ hm.1 K).1,fun e => ⟨portion_good hn e K,
        fun _ _ => stream_ring hm.1 K e⟩⟩⟩
  · intro Ω _ P _ N K h X
    exact ⟨portion_clock h,portion_indep h⟩

end TetrominoDeposition.Cell
