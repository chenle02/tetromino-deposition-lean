/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.ManyConstants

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

lemma many_control (hc : MarkedClocks α P N M)
    (hH : H.Valid) (hr : H.τ+H.ε ≤ 1) (hq : 8 ≤ q)
    (hk : H.K ∈ usable P N M H a q)
    (ht : 1 ≤ T) (hw : |w| < a) (hs : 1 ≤ (s:ℝ)) (he : a ≤ e)
    (t : Time) (X : ℝ) :
    let v := velocity P N (marks ∘ M)
    let D := 4000*(pieceBound H v a w s e e)^q + T^(-10*q)
    (∀ x y : ℤ, tiltLoss v a s ((x:ℝ)-y) w ≤ e →
      P.real (joinFailure N M (t+s) s x y (bestValue v a s ((x:ℝ)-y)-54*e)) ≤ D) →
    P.real (highOutputs N M t s w (fun z => (z:ℝ) ∈ Icc X (X+width v a s w e))
      ((s:ℝ)*v w+56*e)) ≤ (10000000*(envelope H v a w s e/e))^q + T^(-5*q) := by
  intro v D hlink
  have hp := ((abs_nonneg w).trans_lt hw).trans_le he
  have hs' := zero_lt_one.trans_le hs
  have hf := cell_even hc
  have hv := cell_convex hc
  obtain ⟨y,F,hF⟩ := two_outputs hv hf hw hs' he X
  have h₀ := envelope_nonneg hH hw hs' v e
  have hD : 0 ≤ D := by unfold D pieceBound; positivity
  refine le_trans (two_output_test hc _ F y hD hF hlink ?_)
    (many_bill hH hr hq ht hw hs' hp v)
  intro i
  have h₂ : 1 ≤ ((s+s:Time):ℝ) := by rw [NNReal.coe_add]; linarith
  refine (terminal_high_bound hc hk t h₂ hw hp i).trans ?_
  refine Real.rpow_le_rpow (div_nonneg
    (envelope_nonneg hH hw (zero_lt_one.trans_le h₂) v e) hp.le) ?_ (by linarith)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (double_envelope hH hv hf hw hs hp) hp.le

end Chord

end TetrominoDeposition.Cell
