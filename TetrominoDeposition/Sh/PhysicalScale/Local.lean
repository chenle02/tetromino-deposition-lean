/-
Le Chen. II, Chapter 20. Based on Cell.PhysicalStrictDrop modules Interface, ReaderLine,
ReaderSite, Reader.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Data
public import TetrominoDeposition.Cell.CommonOrderTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Sh.PhysicalScale.Drop

open Graphical Cell Endgame
open Cell.PhysicalStrictDrop Cell.PhysicalStrictDrop.Reader

def sqValues (n : Counts) (a : Marks) (w t : Time) (v b ζ p l z : ℝ) : Set ℝ :=
  {u | ∃ x y q : ℤ, q ∈ prices n a w (w + t) x y ∧
    |(y : ℝ) - z| ≤ ζ * b ^ 2 ∧ u = objective t v b p l x y q}

structure sqReads (G : Reader) (t : Time) (v b ζ p l : ℝ) : Prop where
  meas : ∀ w z, Measurable (G w z)
  best : ∀ w z n a, good n → IsGreatest (sqValues n a w t v b ζ p l z) (G w z (n,a))
  past : ∀ (w : Time) (z : ℝ), ∃ F : Counts × Marks → ℝ, Measurable F ∧
    ∀ n a, G w z (n,a) = F (stopped n a (w+t))
  future : ∀ w z n a, good n → G w z (n,a) = G 0 z (resumeAt w (n,a))

section
variable {n : Counts} {a : Marks} {w t : Time} {v b r : ℝ} {x y q : ℤ}

def sqLine (w t : Time) (v b r : ℝ) (y : ℤ) (X : Counts × Marks) :=
  (run 1 X.1 Sh.full w (ramp b r y) (w+t) y - (t : ℝ) * v) / b - r

lemma sqLine_meas : Measurable (sqLine w t v b r y) :=
  (((run_meas w (w+t) (ramp b r y) y).sub_const _).div_const _).sub_const _

lemma line_best (hn : good n) :
    IsGreatest {u : ℝ | ∃ x q : ℤ, q ∈ prices n a w (w+t) x y ∧
      u = ramp b r y x + q}
      (run 1 (stopped n a (w+t)).1 Sh.full w (ramp b r y) (w+t) y) := by
  have H := run_maximum (s := w) (t := w+t)
    (Cell.PhysicalModulus.good_stopped hn a (w+t)) (stopped n a (w+t)).2 (ramp b r y) y
  simp only [prices,Set.mem_ofPred_eq,word_stopped _ _ (le_refl (w+t))] at H
  exact H

lemma sqLine_future (hn : good n) :
    sqLine w t v b r y (stopped n a (w+t)) =
      sqLine 0 t v b r y (stopped (resumeAt w (n,a)).1 (resumeAt w (n,a)).2 (0+t)) := by
  have H := line_best (a := (resumeAt w (n,a)).2) (w := 0) (t := t) (b := b) (r := r) (y := y)
    (((markedRestart.{0}).1 w).2 n hn a).1
  have Q := line_best (a := a) (w := w) (t := t) (b := b) (r := r) (y := y) hn
  have HH := H
  simp only [zero_add,prices_restart hn] at HH
  unfold sqLine
  rw [zero_add,Q.unique HH]

lemma sqAffine_le_line (hn : good n) (hb : 0 < b) (hq : q ∈ prices n a w (w+t) x y) :
    affine t v b r x y q ≤ sqLine w t v b r y (stopped n a (w+t)) := by
  rw [affine_eq hb, sqLine]
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (sub_le_sub_right ((line_best hn).2 ⟨x,q,hq,rfl⟩) _) hb.le) _

lemma sqLine_attained (hn : good n) (hb : 0 < b) :
    ∃ x q : ℤ, q ∈ prices n a w (w+t) x y ∧
      sqLine w t v b r y (stopped n a (w+t)) = affine t v b r x y q := by
  obtain ⟨x,q,hq,he⟩ := (line_best (a := a) (w := w) (t := t) (b := b) (r := r) (y := y) hn).1
  exact ⟨x,q,hq,by rw [sqLine,affine_eq hb,he]⟩

end

section
variable {n : Counts} {a : Marks} {w t : Time} {v b p l : ℝ} {x y q : ℤ}

def sqSite (w t : Time) (v b p l : ℝ) (y : ℤ) (X : Counts × Marks) :=
  max (sqLine w t v b (p+l) y X) (sqLine w t v b (p-l) y X)

lemma sqSite_meas : Measurable (sqSite w t v b p l y) :=
  sqLine_meas.max sqLine_meas

lemma sqSite_future (hn : good n) :
    sqSite w t v b p l y (stopped n a (w+t)) =
      sqSite 0 t v b p l y (stopped (resumeAt w (n,a)).1 (resumeAt w (n,a)).2 (0+t)) := by
  rw [sqSite, sqSite, sqLine_future hn, sqLine_future hn]

lemma sqObjective_le_site (hn : good n) (hb : 0 < b) (hl : 0 < l)
    (hq : q ∈ prices n a w (w+t) x y) :
    objective t v b p l x y q ≤ sqSite w t v b p l y (stopped n a (w+t)) := by
  rw [objective_eq hl]
  exact max_le_max (sqAffine_le_line hn hb hq) (sqAffine_le_line hn hb hq)

lemma sqSite_attained (hn : good n) (hb : 0 < b) (hl : 0 < l) :
    ∃ x q : ℤ, q ∈ prices n a w (w+t) x y ∧
      sqSite w t v b p l y (stopped n a (w+t)) = objective t v b p l x y q := by
  rcases max_choice (sqLine w t v b (p+l) y (stopped n a (w+t)))
    (sqLine w t v b (p-l) y (stopped n a (w+t))) with he | he
  · obtain ⟨x,q,hq,ha⟩ := sqLine_attained (a := a) (w := w) (t := t)
      (v := v) (r := p+l) (y := y) hn hb
    refine ⟨x,q,hq,le_antisymm ?_ (sqObjective_le_site hn hb hl hq)⟩
    rw [sqSite, he, ha, objective_eq hl]
    exact le_max_left _ _
  · obtain ⟨x,q,hq,ha⟩ := sqLine_attained (a := a) (w := w) (t := t)
      (v := v) (r := p-l) (y := y) hn hb
    refine ⟨x,q,hq,le_antisymm ?_ (sqObjective_le_site hn hb hl hq)⟩
    rw [sqSite, he, ha, objective_eq hl]
    exact le_max_right _ _

end

section
variable {n : Counts} {a : Marks} {w t : Time} {v b ζ p l z : ℝ} {y : ℤ}

def sqWindow (w t : Time) (v b ζ p l z : ℝ) (hw : 1 ≤ ζ*b^2) : Counts × Marks → ℝ :=
  (band z (ζ*b^2)).sup' (band_nonempty z hw) (sqSite w t v b p l)

lemma sqWindow_meas (hw : 1 ≤ ζ*b^2) : Measurable (sqWindow w t v b ζ p l z hw) :=
  Finset.measurable_sup' _ (fun _ _ => sqSite_meas)

lemma sqWindow_best (hw : 1 ≤ ζ*b^2) (hb : 0 < b) (hl : 0 < l) (hn : good n) :
    IsGreatest (sqValues n a w t v b ζ p l z)
      (sqWindow w t v b ζ p l z hw (stopped n a (w+t))) := by
  rw [sqWindow, Finset.sup'_apply]
  constructor
  · obtain ⟨y,hy,he⟩ := Finset.exists_mem_eq_sup' (band_nonempty z hw)
      (fun i => sqSite w t v b p l i (stopped n a (w+t)))
    obtain ⟨x,q,hq,hu⟩ := sqSite_attained (a := a) (w := w) (t := t)
      (v := v) (p := p) (y := y) hn hb hl
    exact ⟨x,y,q,hq,mem_band.mp hy,he.trans hu⟩
  · rintro _ ⟨x,y,q,hq,hy,rfl⟩
    exact (Finset.le_sup'_iff _).mpr ⟨y,mem_band.mpr hy,sqObjective_le_site hn hb hl hq⟩

lemma sqWindow_future (hw : 1 ≤ ζ*b^2) (hn : good n) :
    sqWindow w t v b ζ p l z hw (stopped n a (w+t)) =
      sqWindow 0 t v b ζ p l z hw
        (stopped (resumeAt w (n,a)).1 (resumeAt w (n,a)).2 (0+t)) := by
  rw [sqWindow, sqWindow, Finset.sup'_apply, Finset.sup'_apply]
  exact Finset.sup'_congr _ rfl fun _ _ => sqSite_future hn

end

/-- Two affine tilts at each output give the exact penalized maximum on the slab. -/
lemma sqReader_exists (t : Time) (v b ζ p l : ℝ) (hb : 0 < b) (hw : 1 ≤ ζ*b^2) (hl : 0 < l) :
    ∃ G : Reader, sqReads G t v b ζ p l := by
  refine ⟨fun w z X => sqWindow w t v b ζ p l z hw (stopped X.1 X.2 (w+t)), ?_⟩
  exact ⟨fun w _ => (sqWindow_meas hw).comp (measurable_stopped (w+t)),
    fun _ _ _ _ hn => sqWindow_best hw hb hl hn,
    fun _ _ => ⟨_, sqWindow_meas hw, fun _ _ => rfl⟩,
    fun _ _ _ _ hn => sqWindow_future hw hn⟩

end TetrominoDeposition.Sh.PhysicalScale.Drop
