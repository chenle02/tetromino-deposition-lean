/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.CutPower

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

lemma excess_rate {ρ l : ℝ} (ht : 1 ≤ T) (hρ : tp T (-3) ≤ ρ)
    (hl : tp T 712/2 ≤ l) (he : e ≤ tp T 510) (hE : E ≤ tp T 510)
    (hg : 0 < g) (hc : 114*tp T 510 ≤ g*tp T 609) :
    (E+56*e)/ρ ≤ g*(tp T (-50))^2*l := by
  have hp := (tp_pos ht _).trans_le hρ
  have hd := mul_nonneg hg.le (sq_nonneg (tp T (-50)))
  rw [div_le_iff₀ hp]
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hl hd) hρ
    (tp_pos ht _).le (mul_nonneg hd (by linarith only [hl,tp_pos ht 712])))
  rw [show g*tp T (-50)^2*(tp T 712/2)*tp T (-3) =
    g*((tp T (-50)*tp T (-50))*(tp T 712*tp T (-3)))/2 by ring,
    tp_mul ht,tp_mul ht,tp_mul ht]
  norm_num
  linarith only [hc,hE,he]

lemma excess_loss {ρ : ℝ} (ht : 1 ≤ T) (hρ : tp T (-3) ≤ ρ)
    (he : 0 < e) (hE : E ≤ tp T 5*e) (hc : 57*tp T (-45) ≤ tp T (-3)) :
    tp T (-50)*((E+56*e)/ρ) ≤ e := by
  have hp := (tp_pos ht _).trans_le hρ
  have h₁ : e ≤ tp T 5*e := le_mul_of_one_le_left he.le (one_le_tp ht (by norm_num))
  have h₂ : E+56*e ≤ 57*tp T 5*e := by linarith only [hE,h₁]
  rw [← mul_div_assoc,div_le_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left h₂ (tp_pos ht (-50)).le).trans ?_
  rw [show tp T (-50)*(57*tp T 5*e) = e*(57*(tp T (-50)*tp T 5)) by ring,tp_mul ht]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hρ) he.le
  norm_num
  exact hc

end Chord

end TetrominoDeposition.Cell
