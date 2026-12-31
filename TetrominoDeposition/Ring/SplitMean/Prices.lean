/-
Le Chen. Strict tails and bounds for finite endpoint prices. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitMean.Target
public import TetrominoDeposition.Ring.Peak
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.SplitMean

open Graphical

variable {L : ℕ} [NeZero L] {w : List (Letter (2*L))}

omit [NeZero L] in
lemma fits (hL : 3 ≤ L) (w : List (Letter (2*L))) : Fits w := by
  have width : ∀ g : Mark, Landing.width g ≤ 4 := by decide
  intro a _
  exact lt_of_le_of_lt (width a.2) (by omega)

/-- Lift the maximizing endpoint to its nonnegative representative.
This characterization also covers empty words and negative prices. -/
lemma win_peak (hw : Fits w) (f g : Surface (2*L)) (s : ℝ) :
    wins none f g s w ↔ s < peak (fun x => f x + run w g x) := by
  constructor
  · rintro ⟨x, p, hp, -, hs⟩
    have hi := (paths_top hw g x).2 (Set.mem_image_of_mem _ hp)
    change g p.2.1 + (p.2.2 : ℝ) ≤ run w g x at hi
    refine lt_of_lt_of_le ?_ (le_peak (fun z => f z + run w g z) (x : ZMod (2*L)))
    change s < f x + run w g x
    linarith
  · intro hs
    obtain ⟨x, hx⟩ := peak_attained (fun z => f z + run w g z)
    rw [hx] at hs
    obtain ⟨p, hp, he⟩ := (paths_top hw g x.val).1
    refine ⟨x.val, p, hp, trivial, ?_⟩
    change g p.2.1 + (p.2.2 : ℝ) = run w g (x.val : ℤ) at he
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at he ⊢
    change s < f x + run w g x at hs
    linarith

lemma top_peak (hw : Fits w) (f g : Surface (2*L)) :
    ArcGain.top f g w = peak (fun x => f x + run w g x) := by
  unfold ArcGain.top
  simp only [win_peak hw, not_lt]
  exact csInf_Ici

lemma top_bounds (hw : Fits w) (f g : Surface (2*L)) :
    f 0 + g 0 ≤ ArcGain.top f g w ∧
      ArcGain.top f g w ≤ peak f + peak g + 4 * (w.length : ℝ) := by
  rw [top_peak hw]
  constructor
  · exact (add_le_add le_rfl (run_grows hw g 0)).trans
      (le_peak (fun z => f z + run w g z) 0)
  · obtain ⟨x, hx⟩ := peak_attained (fun z => f z + run w g z)
    obtain ⟨y, hy⟩ := peak_attained (run w 0)
    rw [hx, add_assoc]
    refine add_le_add (le_peak f x) ((le_peak (run w g) x).trans ((peak_upper hw g).trans ?_))
    rw [hy]
    exact add_le_add le_rfl (run_bound hw y)

end TetrominoDeposition.Ring.SplitMean
