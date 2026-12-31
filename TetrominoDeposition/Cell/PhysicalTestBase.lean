/-
Le Chen. Three tests at zero slope in physical units. Book, Chapters 14, 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalTestTarget
public import TetrominoDeposition.Ages.SlabCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Ages Shells.Variables

namespace PhysicalTest

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (X : Diagram Ω)

abbrev speedV := velocity X.law X.N (marks ∘ X.B)

abbrev S := scoreFromZero X.N (marks ∘ X.B) .output

abbrev duration (s : Time) : ℝ := (X.α:ℝ) * s

lemma duration_zero : duration X 0 = 0 := by simp [duration]

lemma duration_nonneg (s : Time) : 0 ≤ duration X s := mul_nonneg X.pos.le s.2

lemma duration_le {s t : Time} (h : s ≤ t) : duration X s ≤ duration X t :=
  mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h) X.pos.le

lemma duration_physical {p : ℝ} (hp : 0 ≤ p) : duration X (X.physical p) = p := by
  unfold duration Diagram.physical
  rw [Real.coe_toNNReal _ (div_nonneg hp X.pos.le), mul_div_cancel₀ _ X.pos.ne']

lemma physical_duration (s : Time) : X.physical (duration X s) = s := by
  unfold Diagram.physical duration
  rw [mul_div_cancel_left₀ _ X.pos.ne', Real.toNNReal_coe]

lemma first_window (t : Time) : X.slab 0 (duration X t) = initialWindow t := by
  apply Subtype.ext
  apply Prod.ext
  · rw [X.slab_start]
    simp [Diagram.physical, initialWindow]
  · rw [X.slab_finish le_rfl (duration_nonneg X t), zero_add, physical_duration]
    rfl

lemma d_sq : X.d ^ 2 = (X.α:ℝ) := Real.sq_sqrt X.pos.le

lemma center (s : Time) :
    X.drift * duration X s + duration X s * X.speed 0 = X.d * ((s:ℝ) * speedV X 0) := by
  unfold Diagram.speed speedV duration
  rw [zero_div, ← d_sq X]
  have hd := X.d_pos
  field_simp
  ring

end PhysicalTest

end TetrominoDeposition.Cell
