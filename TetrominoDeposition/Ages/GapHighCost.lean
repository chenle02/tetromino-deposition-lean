/-
Le Chen. The probability cost of a large excess over the fitted slope. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapNet
public import TetrominoDeposition.Ages.GapSteerHigh
public import TetrominoDeposition.Ages.GapFiber

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma high_cost {ρ η M r : ℝ} (n : ℕ) (F : Finset ℤ)
    (hF : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n → ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧
      |(i:ℝ)-j| ≤ ρ*Y.W n)
    (hr : ρ ≤ δ)
    (hε : 2*r+(1+M)*δ+η*(A+1) ≤ ε)
    (hs : ∀ x y : ℤ, |(x:ℝ)-y| ≤ ρ*Y.W n →
      3/4 ≤ X.law.real (X.success 0 t 0 (δ*Y.B n) x y)) :
    3/4*ν.real (Y.high n A ε) ≤
      ν.real {P | M < |Y.S n P|} + ((ν.prod X.law).real
        {z | r*Y.B n < |X.current t 0 z|} + ((ν.prod X.law).real
          {z | η < |Y.S n (after X t z)-Y.S n z.1|} + (ν.prod X.law).real
            {z | ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧ r*Y.B n < |Y.dev n (after X t z) j|})) := by
  have hν := G.limit.1
  have hm : MeasurableSet {P | M < |Y.S n P|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (Y.S_measurable n))
  have hp : (ν.prod X.law).real {z | M < |Y.S n z.1|} = ν.real {P | M < |Y.S n P|} := by
    exact congrArg ENNReal.toReal ((measurePreserving_fst (μ := ν) (ν := X.law)).measure_preimage
      hm.nullMeasurableSet)
  rw [← hp]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))))
  refine fiber_lower (by norm_num) (Y.high_measurable n A ε).nullMeasurableSet ?_
  filter_upwards [G.limit.2.1] with P hP h
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨j,hj,hj',hij⟩ := hF i hi
  refine (hs i j hij).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [G.kernel.1] with ω hω hs'
  by_contra hbad
  obtain ⟨h₁,h₂⟩ := not_or.mp hbad
  obtain ⟨h₃,h₄⟩ := not_or.mp h₂
  obtain ⟨h₅,h₆⟩ := not_or.mp h₄
  exact Y.steer_high G n hω.1 hω.2 hP hi' (hij.trans (mul_le_mul_of_nonneg_right hr
    (G.W_pos (Y.one n)).le)) hj' hs' (not_lt.mp h₁) (not_lt.mp h₅)
    (le_of_not_gt fun hx => h₆ ⟨j,hj,hj',hx⟩) (not_lt.mp h₃) hε

end GapRow

end Diagram

end TetrominoDeposition.Ages
