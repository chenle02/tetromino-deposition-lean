/-
Le Chen. A tilted maximum read from the corresponding slab. Book, Chapter 16
(E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Interface
public import TetrominoDeposition.Cell.PhysicalScaleRatioIndep

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.PhysicalStrictDrop.Reader

open Graphical PhysicalScaleRatio

variable {n : Counts} {a : Marks} {w t : Time} {v b r : ℝ} {x y q : ℤ}

def ramp (b r : ℝ) (y x : ℤ) : ℝ := (r / b) * ((x : ℝ) - y)

def affine (t : Time) (v b r : ℝ) (x y q : ℤ) : ℝ :=
  ((q : ℝ) - (t : ℝ) * v) / b + r * (((x : ℝ) - y) / b ^ 2 - 1)

/-- The input to this reader is stopped at the right endpoint. -/
def line (w t : Time) (v b r : ℝ) (y : ℤ) (X : Counts × Marks) :=
  (flowRead w (w+t) y (X, ramp b r y) - (t : ℝ) * v) / b - r

lemma line_meas : Measurable (line w t v b r y) := by
  have hm : Measurable (fun X => flowRead w (w+t) y (X, ramp b r y)) :=
    (measurable_flowRead _ _ _).comp (measurable_id.prodMk measurable_const)
  unfold line
  fun_prop

lemma line_eq :
    line w t v b r y (stopped n a (w+t)) =
      (flow realStep n a w (ramp b r y) (w+t) y - (t : ℝ) * v) / b - r := by
  rw [line, flow_eq_flowRead]

lemma line_future (hn : good n) :
    line w t v b r y (stopped n a (w+t)) =
      line 0 t v b r y (stopped (resumeAt w (n,a)).1 (resumeAt w (n,a)).2 (0+t)) := by
  rw [line_eq, line_eq, zero_add, flow_resume_shift_eq hn w 0 t bot_le, add_zero]

lemma affine_eq (hb : 0 < b) :
    affine t v b r x y q =
      (ramp b r y x + (q : ℝ) - (t : ℝ) * v) / b - r := by
  unfold affine ramp
  field_simp
  ring

lemma affine_le_line (hn : good n) (hb : 0 < b) (hq : q ∈ weightsAt n a w (w+t) x y) :
    affine t v b r x y q ≤ line w t v b r y (stopped n a (w+t)) := by
  rw [affine_eq hb, line_eq]
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (sub_le_sub_right (weights_le_flow hn (ramp b r y) hq) _) hb.le) _

lemma line_attained (hn : good n) (hb : 0 < b) :
    ∃ x q : ℤ, q ∈ weightsAt n a w (w+t) x y ∧
      line w t v b r y (stopped n a (w+t)) = affine t v b r x y q := by
  obtain ⟨p,hp,he⟩ := (profile_max (b := a) (s := w) (t := w+t) (y := y) hn (ramp b r y)).1
  refine ⟨p.2.1, p.2.2, ⟨p.1,hp⟩, ?_⟩
  rw [line_eq, affine_eq hb, ← he]
  rfl

end TetrominoDeposition.Cell.PhysicalStrictDrop.Reader
