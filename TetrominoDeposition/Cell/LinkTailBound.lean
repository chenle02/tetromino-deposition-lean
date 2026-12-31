/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.LinkTests
public import TetrominoDeposition.Cell.ThousandthPowers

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

lemma test_scale (ht : 1 ≤ T) (hC : C ≤ tp T 2) (hd : (d:ℝ) ≤ tp T 801) :
    C*longScale (1/1000) d/(tp T (-4)*tp T 411) ≤ tp T (-2) := by
  have he : longScale (1/1000) d ≤ tp T 402 := by
    refine (Real.rpow_le_rpow d.2 hd (by norm_num : 0 ≤ (1:ℝ)/2+1/1000)).trans ?_
    unfold tp
    rw [← Real.rpow_mul (zero_le_one.trans ht)]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  rw [div_le_iff₀ (mul_pos (tp_pos ht _) (tp_pos ht _))]
  refine (mul_le_mul hC he (Real.rpow_nonneg d.2 _) (tp_pos ht _).le).trans ?_
  rw [tp_mul ht,tp_mul ht (-4),tp_mul ht]
  exact tp_mono ht (by norm_num)

lemma link_tail (hc : MarkedClocks α P N M) (ha : 0 < (α:ℝ)) (hV : 1 < V)
    (hq : 8 ≤ q) :
    ∀ᶠ T : ℝ in atTop, LinkTail P N M V (tp T (-4)*tp T 411) (tp T 801) (T^(-20*q)) := by
  have hq' : 0 < 10000*q := by linarith
  obtain ⟨C,hC,hf⟩ := score_power_tail hc ha (by linarith : 0 < V+2)
    (by norm_num : (0:ℝ) < 1/1000) hq'
  filter_upwards [eventually_ge_atTop (1:ℝ),tp_grows (by norm_num : (0:ℝ) < 2) C] with T ht hu
  intro d hd hd' w hw y
  have hx := mul_pos (tp_pos ht (-4)) (tp_pos ht 411)
  refine (hf d hd w (by linarith) y _ hx).trans
    ((Real.rpow_le_rpow (div_nonneg
      (mul_nonneg hC.le (Real.rpow_nonneg d.2 _)) hx.le) (test_scale ht hu hd') hq'.le).trans_eq ?_)
  unfold tp
  rw [← Real.rpow_mul (zero_le_one.trans ht)]
  congr 1
  ring

end Chord

end TetrominoDeposition.Cell
