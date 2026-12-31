/-
Le Chen. Zero-duration case of the two exponential bounds. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Travel
public import TetrominoDeposition.Ages.GuardPenaltyStep
public import TetrominoDeposition.Cell.Stay
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u a r k K D w σ t L m A B : ℝ} {i j : ℤ}

def TravelEstimate (X : Diagram Ω) (u r σ k t L D w m : ℝ) (n : ℕ) : Prop :=
  ∀ A B : ℝ, X.law.real (X.travel 0 (n*r) u σ A B 0)ᶜ ≤
    Real.exp (t*((A-n*(σ*m))/w+n*(k/8))) + Real.exp (k/4*(n*L-B/D))

lemma travel_start (hk : X.KernelInput) (ht : 0 < t) (hw : 0 < w) (hc : 0 < k)
    (hD : 0 < D) (u r σ L m : ℝ) : X.TravelEstimate u r σ k t L D w m 0 := by
  intro A B
  simp only [Nat.cast_zero,zero_mul,sub_zero,add_zero,zero_sub]
  by_cases ha : A ≤ 0
  · by_cases hb : 0 ≤ B
    · have he : (X.travel 0 0 u σ A B 0)ᶜ =ᵐ[X.law] ∅ := by
        filter_upwards [hk.1] with ω hω
        refine iff_of_false (fun h' => h' ⟨0,0,?_,by simpa using ha,by simpa using hb⟩)
          (notMem_empty _)
        refine ⟨0,?_,by simp⟩
        have hh : (X.slab 0 0).val.2 = (X.slab 0 0).val.1 := by
          simp [slab,Cell.moveWindow,Cell.initialWindow,physical]
        rw [hh,Cell.passage_instant hω.1]
        simp
      rw [measureReal_def,measure_congr he,measure_empty,ENNReal.toReal_zero]
      positivity
    exact measureReal_le_one.trans (le_add_of_nonneg_of_le (Real.exp_pos _).le
      (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity)
        (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hD.le)))))
  exact measureReal_le_one.trans (le_add_of_le_of_nonneg (Real.one_le_exp_iff.mpr
    (mul_nonneg ht.le (div_nonneg (le_of_not_ge ha) hw.le))) (Real.exp_pos _).le)

end Diagram

end TetrominoDeposition.Ages
