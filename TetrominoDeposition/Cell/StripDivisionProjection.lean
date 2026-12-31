/-
Le Chen. Project the ramp onto the child effects. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionRetained
public import TetrominoDeposition.Cell.ChildCountClosure
public import TetrominoDeposition.Cell.ClipTranslationsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

lemma project {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {T s l : Time} {j n : ℕ} (hc : MarkedClocks α ρ frames flags)
    (hT : 0 < T) (hj : 0 < j) (hn : 0 < n) (ht : (j:Time)*s = T) (hs : (n:Time)*l = s)
    (u : ℝ) (b : Bool) (m z q : ℝ) :
    let G := rampTail b m z q ∘ recordScore T u
    MemLp (G ∘ tape) 2 ρ →
    childEnergy ρ tape G s l j n = across j n (fun i k =>
      pairing ρ (G ∘ tape) (childEffect ρ tape G ((i:Time)*s) s ((k:Time)*l) l)) := by
  intro G hm
  have count := childCount α Film ρ frames flags hc T hT u _ (ramp_meas b m z q)
  dsimp only at count
  rw [show (fun f => (frames f,marks (flags f))) = tape from record_tape] at count
  have h := ((count hm s j hj ht).2.2.1 l n hn hs).2
  simp only [← tape_eq] at h
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk =>
    (h i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk)).2

end StripDivision

end TetrominoDeposition.Cell
