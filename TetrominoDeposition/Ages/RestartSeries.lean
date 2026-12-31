/-
Le Chen. Cost of one restart over all signed box changes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RealPartition
public import TetrominoDeposition.Ages.ReadGrid
public import TetrominoDeposition.Ages.CrossBudgetSum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {e z M : ℝ} {A D : Set Ω} {S : ℤ → Set Ω}

lemma restart_series (h : LineInput.{v}) (ha : X.Reads (X.future e) A)
    (hs : ∀ i, X.Reads (X.past e) (S i))
    (hd : ∀ᵐ ω ∂X.law, ω ∈ A → ω ∈ D → ∃ i, ω ∈ S i)
    (hM : 0 ≤ M)
    (hi : ∀ i, X.law.real (S i) ≤ M * Real.exp (-(z-7+|(i:ℝ)|/2))) :
    X.law.real (A ∩ D) ≤
      (M * Real.exp (-z) * Real.exp 7 * crossSum 1) * X.law.real A := by
  have hx := (X.clock_cut h e).2.2
  obtain ⟨ht,hb⟩ := cross_series hM (fun _ => measureReal_nonneg) hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb measureReal_nonneg)
  refine real_cover (A := fun i => S i ∩ A) ?_ ?_ (ht.hasSum.mul_right (X.law.real A))
  · filter_upwards [hd] with ω hω h'
    obtain ⟨i,hi'⟩ := hω h'.1 h'.2
    exact ⟨i,hi',h'.1⟩
  · exact fun i => ((hs i).indep ha hx).le

lemma trivial_exp_bound (X : Diagram Ω) (hz : z ≤ 6) (D : Set Ω) :
    X.law.real D ≤ Real.exp 6 * Real.exp (-z) := by
  rw [← Real.exp_add]
  refine (measureReal_mono (subset_univ D)).trans ?_
  rw [probReal_univ,Real.one_le_exp_iff,← sub_eq_add_neg]
  exact sub_nonneg.mpr hz

end Diagram

end TetrominoDeposition.Ages
