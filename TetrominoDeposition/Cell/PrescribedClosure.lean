/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.ManyControl

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem manyTerminals : ManyTerminals.{v} := by
  intro α ha Ω _ P _ N M hc v a c q ha' hc' hq h₀ hm
  filter_upwards [prescribed α ha Ω P N M hc a c q ha' hc' hq h₀ hm,
    eventually_ge_atTop (1:ℝ),tp_grows (by norm_num : (0:ℝ) < 480) a] with T h ht hT
  intro H hH hr hp hk t s w e hw hρ hs hu he he' X W F
  have hs' := (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 96/100)).trans hs
  have he₁ : a ≤ e := by
    rw [tp,show (480:ℝ)/1000 = 48/100 by norm_num] at hT
    exact hT.trans he
  refine ⟨high_outputs_meas hc t s w (fun z => (z:ℝ) ∈ Icc X (X+width v a s w e))
    ((s:ℝ)*v w+56*e),many_control hc hH hr hq hk ht hw hs' he₁ t X ?_⟩
  have hs₁ := (Real.rpow_le_rpow_of_exponent_le ht
    (by norm_num : (89:ℝ)/100 ≤ 96/100)).trans hs
  have he₂ := (Real.rpow_le_rpow_of_exponent_le ht
    (by norm_num : (44:ℝ)/100 ≤ 48/100)).trans he
  have he₃ := ha'.le.trans he₁
  have hE := le_mul_of_one_le_left he₃ (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 5/1000))
  intro x y hxy
  exact (h H hH hr hp hk (t+s) s w e e hw hρ hs₁ (by linarith) he₂ he' he₃ he' hE x y hxy).2

theorem prescribedAndMany : PrescribedAndMany.{v} :=
  ⟨prescribed,manyTerminals⟩

end TetrominoDeposition.Cell
