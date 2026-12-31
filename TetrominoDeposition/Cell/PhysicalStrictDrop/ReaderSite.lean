/-
Le Chen. The two slopes at a fixed physical output. Book, Chapter 16 (E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.ReaderLine

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.PhysicalStrictDrop.Reader

open Graphical

variable {n : Counts} {a : Marks} {w t : Time} {v b p l : ℝ} {x y q : ℤ}

/-- Select the larger affine branch of the displacement penalty. -/
lemma objective_eq (hl : 0 < l) :
    objective t v b p l x y q =
      max (affine t v b (p+l) x y q) (affine t v b (p-l) x y q) := by
  unfold objective affine
  generalize ((x : ℝ) - y) / b ^ 2 - 1 = d
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd, max_eq_left (by linarith only [mul_nonneg hl.le hd])]
    ring
  · rw [abs_of_nonpos hd, max_eq_right (by linarith only [mul_nonpos_of_nonneg_of_nonpos hl.le hd])]
    ring

def site (w t : Time) (v b p l : ℝ) (y : ℤ) (X : Counts × Marks) :=
  max (line w t v b (p+l) y X) (line w t v b (p-l) y X)

lemma site_meas : Measurable (site w t v b p l y) :=
  line_meas.max line_meas

lemma site_future (hn : good n) :
    site w t v b p l y (stopped n a (w+t)) =
      site 0 t v b p l y (stopped (resumeAt w (n,a)).1 (resumeAt w (n,a)).2 (0+t)) := by
  rw [site, site, line_future hn, line_future hn]

lemma objective_le_site (hn : good n) (hb : 0 < b) (hl : 0 < l)
    (hq : q ∈ weightsAt n a w (w+t) x y) :
    objective t v b p l x y q ≤ site w t v b p l y (stopped n a (w+t)) := by
  rw [objective_eq hl]
  exact max_le_max (affine_le_line hn hb hq) (affine_le_line hn hb hq)

lemma site_attained (hn : good n) (hb : 0 < b) (hl : 0 < l) :
    ∃ x q : ℤ, q ∈ weightsAt n a w (w+t) x y ∧
      site w t v b p l y (stopped n a (w+t)) = objective t v b p l x y q := by
  rcases max_choice (line w t v b (p+l) y (stopped n a (w+t)))
    (line w t v b (p-l) y (stopped n a (w+t))) with he | he
  · obtain ⟨x,q,hq,ha⟩ := line_attained (a := a) (w := w) (t := t)
      (v := v) (r := p+l) (y := y) hn hb
    refine ⟨x,q,hq,le_antisymm ?_ (objective_le_site hn hb hl hq)⟩
    rw [site, he, ha, objective_eq hl]
    exact le_max_left _ _
  · obtain ⟨x,q,hq,ha⟩ := line_attained (a := a) (w := w) (t := t)
      (v := v) (r := p-l) (y := y) hn hb
    refine ⟨x,q,hq,le_antisymm ?_ (objective_le_site hn hb hl hq)⟩
    rw [site, he, ha, objective_eq hl]
    exact le_max_right _ _

end TetrominoDeposition.Cell.PhysicalStrictDrop.Reader
