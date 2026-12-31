/-
Le Chen. The attained maximum over a finite window of outputs. Book, Chapter 16
(E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.ReaderSite

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

namespace Reader

variable {n : Counts} {a : Marks} {w t : Time} {v b ζ p l z : ℝ} {y : ℤ}

def band (z R : ℝ) : Finset ℤ := Finset.Icc ⌈z-R⌉ ⌊z+R⌋

lemma mem_band {R : ℝ} : y ∈ band z R ↔ |(y:ℝ)-z| ≤ R := by
  rw [band, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

lemma band_nonempty (z : ℝ) {R : ℝ} (hR : 1 ≤ R) : (band z R).Nonempty := by
  refine ⟨⌊z⌋, mem_band.mpr (abs_le.mpr ⟨?_,?_⟩)⟩
  · linarith only [hR, Int.lt_floor_add_one z]
  · linarith only [hR, Int.floor_le z]

def window (w t : Time) (v b ζ p l z : ℝ) (hw : 1 ≤ ζ*b^2) : Counts × Marks → ℝ :=
  (band z (ζ*b^2)).sup' (band_nonempty z hw) (site w t v b p l)

lemma window_meas (hw : 1 ≤ ζ*b^2) : Measurable (window w t v b ζ p l z hw) :=
  Finset.measurable_sup' _ (fun _ _ => site_meas)

lemma window_best (hw : 1 ≤ ζ*b^2) (hb : 0 < b) (hl : 0 < l) (hn : good n) :
    IsGreatest (values n a w t v b ζ p l z)
      (window w t v b ζ p l z hw (stopped n a (w+t))) := by
  rw [window, Finset.sup'_apply]
  constructor
  · obtain ⟨y,hy,he⟩ := Finset.exists_mem_eq_sup' (band_nonempty z hw)
      (fun i => site w t v b p l i (stopped n a (w+t)))
    obtain ⟨x,q,hq,hu⟩ := site_attained (a := a) (w := w) (t := t)
      (v := v) (p := p) (y := y) hn hb hl
    exact ⟨x,y,q,hq,mem_band.mp hy,he.trans hu⟩
  · rintro _ ⟨x,y,q,hq,hy,rfl⟩
    exact (Finset.le_sup'_iff _).mpr ⟨y,mem_band.mpr hy,objective_le_site hn hb hl hq⟩

lemma window_future (hw : 1 ≤ ζ*b^2) (hn : good n) :
    window w t v b ζ p l z hw (stopped n a (w+t)) =
      window 0 t v b ζ p l z hw
        (stopped (resumeAt w (n,a)).1 (resumeAt w (n,a)).2 (0+t)) := by
  rw [window, window, Finset.sup'_apply, Finset.sup'_apply]
  exact Finset.sup'_congr _ rfl fun _ _ => site_future hn

end Reader

/-- Two affine tilts at each output give the exact penalized maximum on the slab. -/
lemma reader_exists (t : Time) (v b ζ p l : ℝ) (hb : 0 < b) (hw : 1 ≤ ζ*b^2) (hl : 0 < l) :
    ∃ G : Reader, Reads G t v b ζ p l := by
  refine ⟨fun w z X => Reader.window w t v b ζ p l z hw (stopped X.1 X.2 (w+t)), ?_⟩
  exact ⟨fun w _ => (Reader.window_meas hw).comp (measurable_stopped (w+t)),
    fun _ _ _ _ hn => Reader.window_best hw hb hl hn,
    fun _ _ => ⟨_, Reader.window_meas hw, fun _ _ => rfl⟩,
    fun _ _ _ _ hn => Reader.window_future hw hn⟩

end TetrominoDeposition.Cell.PhysicalStrictDrop
