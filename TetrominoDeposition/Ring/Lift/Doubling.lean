/-
Le Chen. Apply the paired-clock comparison to the exact physical events. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Common
public import TetrominoDeposition.Ring.SplittingClosure
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {L : ℕ} [NeZero L] {n : Counts} {b : Cell.Bits}
  {I : List ℤ} {c d : ℝ}

lemma duplicate_event (hL : 3 ≤ L) (hn : regular n) (b : Cell.Bits)
    (T : Time) (v : Visit) (a : ℝ) :
    wins (some v) 0 0 a (pairedWord univ T [] n (fun _ => false) (rowsFor (2*L) false b)) ↔
      onRing L T v a n b := by
  rw [batch_eq, common_batch L hn, wins_doubled hL _ (word_cells L n b T)]
  rfl

lemma private_event (M : ℕ) [NeZero M] (n : Counts) (b : Cell.Bits)
    (T : Time) (v : Visit) (a : ℝ) :
    wins (some v) 0 0 a (pairedWord univ T [] n (fun _ => true) (rowsFor M true b)) ↔
      onRing M T v a n b := by
  rw [batch_eq,private_batch]
  rfl

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Cell.Bits} {α : unitInterval}

lemma double_le (hL : 3 ≤ L) (h : MarkedClocks α P N B) (hd : 0 ≤ d)
    (I : List ℤ) (T : Time) (a c : ℝ) :
    P {ω | onRing L T (I,c,d) a (N ω) (B ω)} ≤
    P {ω | onRing (2*L) T (I,c,d) a (N ω) (B ω)} := by
  have ho : fixedOutside (univ : Set (ZMod (2*L))) T [] := by simp [fixedOutside]
  have hp : permitted L (Cell.cellLaw α) ([] : List (Background (2*L))) (some (I,c,d)) := by
    exact .inr ⟨hL,cell_support α,by simp,by simpa using hd⟩
  have hs : channelProb false ≤ channelProb true := by simp [channelProb]
  have hc := (ringSplitting.2.2 L (Cell.cellLaw α) T univ [] ho _ hp 0 0 a _ _ hs
    S P N _ _ (endpoint_inputs _ false h)
    S P N _ _ (endpoint_inputs _ true h)).2.2
  refine le_trans (le_of_eq (measure_congr ?_)) (le_trans hc (le_of_eq (measure_congr ?_)))
  · filter_upwards [(depth_and_good (Cell.cell_inputs h).1).2] with ω hω
    exact (duplicate_event hL hω.1 (B ω) T (I,c,d) a).symm
  · exact Eventually.of_forall fun ω => private_event (2*L) (N ω) (B ω) T (I,c,d) a

end TetrominoDeposition.Ring.Lift
