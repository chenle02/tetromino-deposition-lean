/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/Flat.lean.
-/
module

public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Sh.UprightInverse.DoublingTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical Set

variable {n : Counts}

lemma xi_eq_score (hn : good n) (t : Time) (j : ℤ) :
    xi (3/4) n t 0 j = score (3/4) n full j (Cell.initialWindow t) .output 0 := by
  simpa only [xi, Cell.initialWindow, zero_mul, sub_zero] using
    incoming (ρ := (3/4)) hn full j (Cell.initialWindow t) 0

lemma run_eq_score (hn : good n) (t : Time) (j : ℤ) :
    run (3/4) n full 0 0 t j = score (3/4) n full j (Cell.initialWindow t) .output 0 := by
  rw [← xi_eq_score hn, xi]
  simp only [zero_mul]
  rfl

lemma best_le_run (hn : good n) {t : Time} {x y : ℤ} {q : ℝ}
    (hq : best (3/4) n full 0 t x y = ↑q) : q ≤ run (3/4) n full 0 0 t y := by
  obtain ⟨cs,hcs⟩ := ((best_coe hn (bot_le : 0 ≤ t)).mp hq).1
  exact (run_max hn (0 : Profile ℝ)).2 ⟨x,q,cs,hcs,(zero_add q).symm⟩

lemma run_attained (hn : good n) (t : Time) (y : ℤ) :
    ∃ x : ℤ, best (3/4) n full 0 t x y = ↑(run (3/4) n full 0 0 t y) := by
  have H := run_max (ρ := (3/4)) (s := 0) (t := t) (y := y) (b := full) hn (0 : Profile ℝ)
  obtain ⟨x,q,cs,hcs,eq⟩ := H.1
  refine ⟨x,(best_coe hn bot_le).mpr ⟨?_,?_⟩⟩
  · rw [eq, Pi.zero_apply, zero_add]
    exact ⟨cs,hcs⟩
  · rintro a ⟨w,hw⟩
    exact H.2 ⟨x,a,w,hw,(zero_add _).symm⟩

end TetrominoDeposition.Sh.Upright.Inverse.Search
