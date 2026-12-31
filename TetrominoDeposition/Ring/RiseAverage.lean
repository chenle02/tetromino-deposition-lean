/-
Le Chen. One-step gains averaged over an independent launch. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.CellRise
public import TetrominoDeposition.Ring.DiscreteMean
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

def nextGain (α : unitInterval) (h : Surface L) : ℝ :=
  ∫ a, gainAt h a ∂letterLaw L (Cell.cellLaw α)

lemma nextGain_eq (hL : 3 ≤ L) (α : unitInterval) (h : Surface L) :
    nextGain α h =
      (α:ℝ) * ((∑ i, gainAt h (i,Cell.cell true)) / L) + (1 - (α:ℝ)) := by
  unfold nextGain letterLaw
  have hi : Integrable (gainAt h)
      ((uniformOn univ).prod (Cell.cellLaw α)) := Integrable.of_finite
  rw [integral_prod_symm _ hi,Cell.cellLaw,integral_bernoulliMeasure,
    uniform_average,uniform_average,ZMod.card,smul_eq_mul,smul_eq_mul]
  have h₀ (i : ZMod L) : gainAt h (i,Cell.cell false) = 1 := by
    rw [gain_cell hL]
    simp
  simp only [h₀,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    mul_one,div_self (Nat.cast_ne_zero.mpr (NeZero.ne L) : (L:ℝ) ≠ 0)]

lemma nextGain_compare (hL : 3 ≤ L) (α : unitInterval) (h k u : Surface L)
    (hv : cyclicVar h ≤ cyclicVar k + cyclicVar u) :
    nextGain α h ≤ 1 + 4 * nextGain α k + 4 * nextGain α u := by
  have hp : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  let G (v : Surface L) := ∑ i, gainAt v (i,Cell.cell true)
  have hb : G h ≤ L + 4 * G k + 4 * G u := by
    unfold G
    linarith only [gain_edge hL h,hv,edge_gain hL k,edge_gain hL u]
  have hd : G h / L ≤ 1 + 4 * (G k / L) + 4 * (G u / L) := by
    field_simp
    linarith
  rw [nextGain_eq hL,nextGain_eq hL,nextGain_eq hL]
  unfold G at hd
  linarith only [mul_le_mul_of_nonneg_left hd α.2.1,α.2.2]

end TetrominoDeposition.Ring
