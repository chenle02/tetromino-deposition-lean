/-
Le Chen. Exterior agreement for a refreshed child in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripAgreementUnwind
public import TetrominoDeposition.Cell.StripRefreshLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

open Chord

namespace StripAgreement

variable {a l t : Time} {v : SlideList} {f g h : Film} {c ν : ℝ}

lemma read_fire (a l : Time) (v : SlideList) (f g : Film) (z : ℤ) (t : Time) (e : Mark) :
    let r := readChild a l v f (tape g)
    fires r.1 (marks r.2) z t e ↔ fired (refreshChild a l v f g) z t e := by
  dsimp only
  rw [readChild_tape, fired, tape_eq]

/-- Before and at the first cut the films have the same prefix.
Strictly after the last cut use the restarted common suffix. -/
lemma off_child (hg : regular (frames (refreshChild a l v f g)))
    (hh : regular (frames (refreshChild a l v f h))) (ht : 0 < t)
    (ho : t ∉ Ioc a (a+l)) (z : ℤ) (e : Mark) :
    fired (refreshChild a l v f g) z t e ↔ fired (refreshChild a l v f h) z t e := by
  by_cases ha : t ≤ a
  · rw [← fire_early _ ht ha, ← fire_early (refreshChild a l v f h) ht ha,
      refreshChild, refreshChild, refresh_early, refresh_early]
  have hb : a+l < t := lt_of_not_ge fun hb => ho ⟨lt_of_not_ge ha, hb⟩
  rw [← fire_late hg hb, ← fire_late hh hb, refreshChild, refreshChild,
    refresh_late, refresh_late]

lemma in_child (hg : regular (frames (refreshChild a l v f g)))
    (hw : aligned l v c ν g) (ht : t ∈ Ioc a (a+l)) (z : ℤ) (e : Mark) :
    fired (refreshChild a l v f g) z t e ↔
      fired g (z+⌊c+ν*((t-a : Time) : ℝ)⌋) (t-a) e := by
  have hr : t-a ∈ Ioc 0 l :=
    ⟨tsub_pos_of_lt ht.1, tsub_le_iff_right.mpr (by rw [add_comm]; exact ht.2)⟩
  rw [← fire_excerpt hg ht.1 ht.2, refreshChild, refresh_middle, fire_early _ hr.1 hr.2]
  exact hw _ hr z e

end StripAgreement

end TetrominoDeposition.Cell
