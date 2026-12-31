/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.IntervalIndex

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def reached (side : EndFixed) (b T : ℕ) (i : ℤ) : Set Catalogue :=
  {r | ∃ j k : Fin b, ∃ q : ℤ,
    let d := column b i k - j
    probe (initialWindow T) (side.start j d) (side.finish j d) q r}

lemma reached_meas (side : EndFixed) (b T : ℕ) (i : ℤ) :
    MeasurableSet (reached side b T i) :=
  test_exists fun _ => test_exists fun _ => test_exists fun _ => probe_meas _ _ _ _

lemma reached_radius {n : Counts} {m : Marks} {side : EndFixed} {b T : ℕ} {i : ℤ}
    (hn : good n) (hd : exactDepth n) (hi : (n,m) ∈ reached side b T i) :
    |i| ≤ (blockRadius n side b T : ℤ) := by
  obtain ⟨j,k,q,h⟩ := hi
  obtain ⟨a,⟨cs,hc⟩,_⟩ := (probe_iff hn).mp h
  obtain ⟨hx,_,he⟩ := route_bounds _ _ _ _ _ _ _ _ hc
  have hz := (he side).1
  rw [pin_ends] at hz
  rw [abs_ends,abs_sub_comm] at hx
  have hc' := (hd side outputs inputs 0 T bot_le j cs.length).mp hz
  have ht := hc'.trans (depth_peak_le n side j.isLt T)
  exact column_radius (D := peakDepth n side b T) i j k (hx.trans (by omega))

lemma reached_past {n : Counts} (hn : regular n) (m : Marks)
    (side : EndFixed) (b T : ℕ) (i : ℤ) :
    stopped n m T ∈ reached side b T i ↔ (n,m) ∈ reached side b T i := by
  simp only [reached,mem_ofPred_eq,past_probe hn m (show (initialWindow T).val.2 ≤ T from le_rfl)]

end TetrominoDeposition.Cell
