/-
Le Chen. Replacing a suffix by finite prices at its input sites. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Peak
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.SpeedGaps

open Graphical Set

variable {L : ℕ} [NeZero L] {w : List (Letter L)}

/-- A path attaining the maximum for h gives one input site at which
all other initial surfaces can be compared to h. -/
lemma support_site (hw : Fits w) (h : Surface L) :
    ∃ x, ∀ p : Surface L, peak (run w h) - h x ≤ peak (run w p) - p x := by
  obtain ⟨z, hz⟩ := peak_attained (run w h)
  obtain ⟨q, hq, hmax⟩ := (paths_top hw h z.val).1
  refine ⟨(q.2.1 : ZMod L), fun p => ?_⟩
  have hp := (paths_top hw p z.val).2 (mem_image_of_mem _ hq)
  change h q.2.1 + (q.2.2 : ℝ) = run w h (z.val : ℤ) at hmax
  change p q.2.1 + (q.2.2 : ℝ) ≤ run w p (z.val : ℤ) at hp
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hmax hp
  linarith only [hz, hmax, hp, le_peak (run w p) z]

/-- A finite real price for every site. Staying in place bounds each
residual from below. The zero profile gives a finite upper bound. -/
def price (w : List (Letter L)) (x : ZMod L) : ℝ :=
  ⨅ p : Surface L, peak (run w p) - p x

lemma price_eq (hw : Fits w) (h : Surface L) :
    peak (fun x => price w x + h x) = peak (run w h) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx⟩ := peak_attained (fun x => price w x + h x)
    rw [hx]
    apply (le_sub_iff_add_le).mp
    apply ciInf_le _ h
    exact ⟨0, forall_mem_range.mpr fun p =>
      sub_nonneg.mpr ((run_grows hw p x).trans (le_peak _ x))⟩
  · obtain ⟨x, hx⟩ := support_site hw h
    refine le_trans ?_ (le_peak (fun x => price w x + h x) x)
    exact sub_le_iff_le_add.mp (le_ciInf hx)

end TetrominoDeposition.Ring.SpeedGaps
