/-
Le Chen. Visits of the chosen maximizing word on a regular grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripPathUnique

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripPath

variable {n : Counts} {b : Bits} {s t r T : Time} {w : Set Time}
  {x y z a d q : ℤ} {l cs : List ℤ}

variable {F : ℤ → Set Time} {top : Bool}

/-- Every prefix ending in this window misses the forbidden set at the
cut site and at its two neighbours. -/
def clearCuts (F : ℤ → Set Time) (n : Counts) (b : Bits) (y : ℤ)
    (w : Set Time) (l : List ℤ) :=
  ∀ u ∈ w, ∀ p e, l = p ++ e → ∀ z k,
    Route n (marks b) u y (w ∩ Ioi u) p z k →
    ∀ a : ℤ, |a-z| ≤ 1 → u ∉ F a

lemma clear_last (h : clearCuts F n b y w l) (hT : t ∈ w)
    (hl : ∀ v ∈ w, cover n (marks b) y v → v ≤ t) :
    ∀ a : ℤ, |a-y| ≤ 1 → t ∉ F a := by
  apply h t hT [] l rfl y 0
  exact .stop (fun v hv hc => (not_lt_of_ge (hl v hv.1 hc)) hv.2)

lemma inside (h : w = queryTimes top 0 t) {u : Time} (hu : u ∈ w) :
    0 < u ∧ u ≤ t := by
  rw [h, queryTimes] at hu
  split at hu
  · exact hu
  · exact ⟨hu.1,hu.2.le⟩

lemma interior (h : w = queryTimes top 0 t) : Ioo 0 t ⊆ w := by
  rw [h,queryTimes]
  split
  · exact Ioo_subset_Ioc_self
  · exact Set.Subset.rfl

lemma step_size {c : ℤ} {g : Mark} (hf : fires n (marks b) y r g)
    (hc : c ∈ readers g) : |y+c-y| ≤ 1 := by
  rw [← hf.2,marks,(cell_data _).2.1] at hc
  rw [abs_le]
  split at hc <;> simp at hc <;> omega

end StripPath

end TetrominoDeposition.Cell
