/-
Le Chen. The singleton lifted test reads the flat ring height. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Closure
public import TetrominoDeposition.Ring.Walk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring.WeakSign

open Graphical Lift

variable {M : ℕ} [NeZero M]

lemma word_fits (hM : 3 ≤ M) (n : Counts) (b : Cell.Bits) (T : Time) :
    Fits (word M n b T) := by
  intro a ha
  obtain ⟨e,he⟩ := word_cells M n b T a ha
  rw [he,cell_width]
  omega

lemma ring_tail (hM : 3 ≤ M) (n : Counts) (b : Cell.Bits) (T : Time) (a : ℝ) :
    onRing M T ([0],0,0) a n b ↔ a < height (letter M n b) (total (sites M n) T) 0 := by
  have top : IsGreatest ((fun p : List ℤ × ℤ × ℤ => (p.2.2 : ℝ)) '' Paths (word M n b T) 0)
      (height (letter M n b) (total (sites M n) T) 0) := by
    simpa only [Pi.zero_apply,zero_add,Int.cast_zero,height,word] using
      paths_top (word_fits hM n b T) 0 0
  constructor
  · rintro ⟨x,p,hp,⟨hx,_⟩,ha⟩
    obtain rfl := List.mem_singleton.mp hx
    have hq : a < (p.2.2 : ℝ) := by simpa using ha
    exact hq.trans_le (top.2 (mem_image_of_mem _ hp))
  · intro ha
    obtain ⟨p,hp,hq⟩ := top.1
    refine ⟨0,p,hp,⟨by simp,0,by simp,abs_nonneg _⟩,?_⟩
    rw [← hq] at ha
    simpa using ha

lemma height_nonneg (hM : 3 ≤ M) (n : Counts) (b : Cell.Bits) (T : Time) :
    0 ≤ height (letter M n b) (total (sites M n) T) 0 :=
  run_grows (word_fits hM n b T) 0 0

end TetrominoDeposition.Ring.WeakSign
