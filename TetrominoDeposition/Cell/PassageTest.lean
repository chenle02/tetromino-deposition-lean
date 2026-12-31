/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.PrescribedTarget
public import TetrominoDeposition.Cell.FreshTrackingClosure
public import TetrominoDeposition.Cell.VelocityRunClosure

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

/-- A measurable threshold on the future record, including absence. -/
def connectsAt (d : Time) (x y : ℤ) (c : ℝ) : Set Catalogue :=
  {r | ∃ k : ℤ, probe (initialWindow d) x y k r ∧ c ≤ (k:ℝ)}

lemma connects_meas (d : Time) (x y : ℤ) (c : ℝ) :
    MeasurableSet (connectsAt d x y c) :=
  test_exists fun k => (probe_meas _ _ _ _).inter (test_const (c ≤ (k:ℝ)))

lemma connects_iff (hn : good n) (m : Marks) (d : Time) (x y : ℤ) (c : ℝ) :
    (n,m) ∈ connectsAt d x y c ↔ ∃ k ∈ weightsAt n m 0 d x y, c ≤ (k:ℝ) := by
  constructor
  · rintro ⟨k,hk,hk'⟩
    obtain ⟨j,hj,hj'⟩ := (probe_iff hn).mp hk
    exact ⟨j,hj,hk'.trans (by exact_mod_cast hj')⟩
  rintro ⟨k,hk,hk'⟩
  exact ⟨k,(probe_iff hn).mpr ⟨k,hk,le_rfl⟩,hk'⟩

lemma connects_after (hn : good n) (m : Marks) (t d : Time) (x y : ℤ) (c : ℝ) :
    resumeAt t (n,m) ∈ connectsAt d x y c ↔
      ∃ k ∈ weightsAt n m t (t+d) x y, c ≤ (k:ℝ) := by
  have hr := resume_routes hn t m
  have hh (cs : List ℤ) (k : ℤ) := hr.2 (initialWindow d) y cs x k
  simp only [initialWindow,add_zero] at hh
  rw [connects_iff hr.1]
  simp only [weightsAt,mem_ofPred_eq,hh]

end Chord

end TetrominoDeposition.Cell
