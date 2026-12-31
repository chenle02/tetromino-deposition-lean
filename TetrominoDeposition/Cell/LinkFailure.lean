/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.LinkTests
public import TetrominoDeposition.Cell.DeliveryFailure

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

omit [MeasurableSpace Ω] in
lemma missed_as_failed (N : Ω → Counts) (M : Ω → Bits) (l : Time) (x y : ℤ) (c : ℝ) :
    missedLink N M l x y c = failedAt N M 0 l (fun j => j = x) (fun _ => 0) y c := by
  ext ω
  simp [failedAt,delivers,missedLink]

lemma missed_meas (hc : MarkedClocks α P N M) (l : Time) (x y : ℤ) (c : ℝ) :
    NullMeasurableSet (missedLink N M l x y c) P := by
  rw [missed_as_failed]
  exact failure_meas hc (zero_le : 0 ≤ l) _ _ _ _

omit [MeasurableSpace Ω] in
lemma missed_mono (N : Ω → Counts) (M : Ω → Bits) (l : Time) (x y : ℤ)
    (h : c ≤ C) : missedLink N M l x y c ⊆ missedLink N M l x y C := by
  rintro ω hn ⟨k,hk,hk'⟩
  exact hn ⟨k,hk,h.trans hk'⟩

end Chord

end TetrominoDeposition.Cell
