/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.ChangeDetected
public import TetrominoDeposition.Cell.AncestorWinner
public import TetrominoDeposition.Cell.ExitProbability

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {n : Counts} {α : unitInterval}
  {y i j : ℤ} {u : ℝ} {s t r : Time} {B R : Bits} {W : List Letter}
  {h : Profile ℝ} {Z : Board}

lemma same_meas (h : MarkedClocks α P N M) (t : Time) (hy : 1 ≤ y) (u : ℝ) :
    NullMeasurableSet {ω | sameInput (N ω) (M ω) t y u} P := by
  let E (q : ℕ) := {ω | hasChange y u (keepOrdinary (packet t q (N ω) (M ω)))}
  have hm (q) : MeasurableSet (E q) := packet_set h t q (fun w => hasChange y u (keepOrdinary w))
  have hi : MeasurableSet (⋃ k : ℕ, ⋂ q ≥ k, E q) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => hm q
  refine hi.nullMeasurableSet.congr ?_
  filter_upwards [(depth_and_good h.1).2] with ω hn
  obtain ⟨q₀,hq⟩ := eventually_atTop.mp (same_detected hn hy t)
  simp only [mem_iUnion,mem_iInter]
  constructor
  · rintro ⟨k,hk⟩
    exact (hq (max k q₀) (le_max_right _ _) (M ω) u).2.2.2.mpr (hk _ (le_max_left _ _))
  · exact fun he => ⟨q₀,fun q hge => (hq q hge (M ω) u).2.2.2.mp he⟩

end Competition

universe v

open Competition

theorem sharedInput : SharedInput.{v} := by
  refine ⟨?_,?_⟩
  · intro n hn t y hy
    exact ⟨fun _ _ _ _ hr he => same_of_meeting hn hr he,same_detected hn hy t⟩
  · intro α Ω _ P _ N B h t y hy u
    exact same_meas h t hy u

end TetrominoDeposition.Cell
