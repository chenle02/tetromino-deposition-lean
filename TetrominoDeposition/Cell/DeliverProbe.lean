/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.FreshTrackingTarget
public import TetrominoDeposition.Cell.PastRead
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.ScoreFieldLaw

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
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

def rejected (W : Window) (A : ℤ → Prop) (V : ℤ → ℝ) (y : ℤ) (c : ℝ) : Set Catalogue :=
  {r | ¬ ∃ z : ℤ, A z ∧ ∃ k : ℤ, probe W z y k r ∧ c ≤ (k:ℝ) + V z}

lemma rejected_meas (W : Window) (A : ℤ → Prop) (V : ℤ → ℝ) (y : ℤ) (c : ℝ) :
    MeasurableSet (rejected W A V y c) :=
  (test_exists fun z => (test_const (A z)).inter
    (test_exists fun k => (probe_meas W z y k).inter (test_const (c ≤ (k:ℝ)+V z)))).compl

lemma rejected_iff (hn : good n) (b : Marks) (ht : t ≤ l)
    (A : ℤ → Prop) (V : ℤ → ℝ) (y : ℤ) (c : ℝ) :
    atCut l (n,b) ∈ rejected ⟨(t,l),ht⟩ A V y c ↔ ¬ delivers n b t l y A V c := by
  unfold rejected atCut
  simp only [mem_ofPred_eq]
  apply not_congr
  constructor
  · rintro ⟨z,hz,k,hk,hc⟩
    have h := (past_probe hn.1 b (v:=⟨(t,l),ht⟩) le_rfl).mp hk
    obtain ⟨j,hj,hle⟩ := (probe_iff hn).mp h
    exact ⟨z,hz,j,hj,hc.trans (add_le_add_left (by exact_mod_cast hle) _)⟩
  rintro ⟨z,hz,k,hk,hc⟩
  exact ⟨z,hz,k,(past_probe hn.1 b (v:=⟨(t,l),ht⟩) le_rfl).mpr
    ((probe_iff hn).mpr ⟨k,hk,le_rfl⟩),hc⟩

end Chord

end TetrominoDeposition.Cell
