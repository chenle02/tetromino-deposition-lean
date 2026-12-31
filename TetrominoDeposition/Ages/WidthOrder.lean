/-
Le Chen. Widths and cutoffs for two ordered allowances per unit time. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CutoffOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a γ C u cap r p D E : ℝ}

lemma width_order (hs : X.SpeedInput a γ C) (hc : 0 < cap) (u : ℝ)
    (hr : 0 < r) (hp : 0 < p) (hD : 0 < D) (hE : 0 < E) (hle : D/E ≤ r/p) :
    D/E ≤ (D/X.cutoff u cap r D) / (E/X.cutoff u cap p E) ∧
    (D/X.cutoff u cap r D) / (E/X.cutoff u cap p E) ≤ r/p := by
  let x := X.cutoff u cap r D
  let y := X.cutoff u cap p E
  have hx : 0 < x := cutoff_pos hs hc hr hD u
  have hy : 0 < y := cutoff_pos hs hc hp hE u
  have h : D/r ≤ E/p := by
    rw [div_le_div_iff₀ hr hp, mul_comm E]
    exact (div_le_div_iff₀ hE hp).mp hle
  obtain ⟨hxy,hyx⟩ := cutoff_order hs hc u hr hp hD hE h
  change x ≤ y at hxy
  change D/r/(E/p) * y ≤ x at hyx
  change D/E ≤ D/x / (E/y) ∧ D/x / (E/y) ≤ r/p
  constructor
  · rw [div_le_div_iff₀ hE (div_pos hE hy)]
    calc
      _ = D/y * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hD.le hx hxy) hE.le
  · have hz := mul_le_mul_of_nonneg_left hyx (div_pos hr (mul_pos hp hx)).le
    calc
      _ = r / (p*x) * (D/r/(E/p) * y) := by field_simp
      _ ≤ r / (p*x) * x := hz
      _ = _ := by field_simp

lemma width_allowance (hs : X.SpeedInput a γ C) (hc : 0 < cap) (u : ℝ)
    (hr : 0 < r) (hD : 0 < D) (hDE : D ≤ E) :
    X.cutoff u cap r D ≤ X.cutoff u cap r E ∧
    X.cutoff u cap r E ≤ (E/D)*X.cutoff u cap r D ∧
    D/X.cutoff u cap r D ≤ E/X.cutoff u cap r E ∧
    E/X.cutoff u cap r E ≤ (E/D)*(D/X.cutoff u cap r D) := by
  have hE := hD.trans_le hDE
  obtain ⟨h,h'⟩ := cutoff_order hs hc u hr hr hD hE (div_le_div_of_nonneg_right hDE hr.le)
  rw [div_div_div_cancel_right₀ hr.ne',div_mul_eq_mul_div,div_le_iff₀ hE] at h'
  have hx := cutoff_pos hs hc hr hD u
  have hy := cutoff_pos hs hc hr hE u
  refine ⟨h,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hD,mul_comm _ D,mul_comm E]
    exact h'
  · exact (div_le_div_iff₀ hx hy).mpr (h'.trans_eq (mul_comm _ _))
  · rw [← mul_div_assoc,div_mul_cancel₀ _ hD.ne']
    exact div_le_div_of_nonneg_left hE.le hx h

end Diagram

end TetrominoDeposition.Ages
