/-
Le Chen. The reset in two sweeps. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.SecondSweep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {g : Mark}

def resetLevel (g : Mark) (h : Surface L) : ℝ := level g 0 (run (sweep g 0 L) h)

lemma reset_equal (hg : Cell.interacting g) (hw : Landing.width g < L)
    (h k : Surface L) (x : ZMod L) :
    run (resetWord L g) h x - resetLevel g h = run (resetWord L g) k x - resetLevel g k := by
  simp only [resetWord,run_append]
  exact sweep_equal hg hw (linked_of_repeat hg hw h k)
    (anchor_level _ _ _).ge (anchor_level _ _ _).ge x

theorem twoSweeps : TwoSweeps := by
  intro L _ _ g hw hg
  let w := resetWord L g
  let v : Surface L := fun x => run w 0 x - resetLevel g (0 : Surface L)
  have hv (h : Surface L) : run w h = fun x => v x + resetLevel g h := by
    funext x
    exact sub_eq_iff_eq_add.mp (reset_equal hg hw h 0 x)
  obtain ⟨hl,hf⟩ := reset_shape hw
  refine ⟨hl,hf,v,resetLevel g,fun h => ⟨hv h,?_⟩⟩
  change relative (run w h) = relative v
  rw [hv]
  funext x
  exact add_sub_add_right_eq_sub _ _ _

end TetrominoDeposition.Ring
