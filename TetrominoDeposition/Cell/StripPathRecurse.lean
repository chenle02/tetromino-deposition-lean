/-
Le Chen. Visits of the chosen maximizing word on a regular grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripPathClear

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripPath

variable {n : Counts} {b : Bits} {s t r T : Time} {w : Set Time}
  {x y z a d q : ℤ} {l cs : List ℤ}

variable {F : ℤ → Set Time} {top : Bool}

lemma tail_clear {g : Mark} {c : ℤ} (hw : w = queryTimes top 0 t) (hr : r ∈ w)
    (hf : fires n (marks b) y r g) (hh : y-y ∈ footprint g)
    (hl : ∀ v ∈ w, cover n (marks b) y v → v ≤ r) (hc : c ∈ readers g)
    (h : clearCuts F n b y w (c::l)) :
    clearCuts F n b (y+c) (Ioo 0 r) l := by
  intro u hu p e he z k hp
  refine h u (interior hw ⟨hu.1,hu.2.trans_le (inside hw hr).2⟩)
    (c::p) e (by simp [he]) z (weight g (y-y) c + k) ?_
  have hw' : Ioo 0 r ∩ Ioi u = Ioo u r := by
    ext v
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu.1.trans h.1,h.2⟩,h.1⟩⟩
  rw [hw'] at hp
  exact .step ⟨hr,hu.2⟩ hf hh (fun v hv => hl v hv.1) hc hp

lemma clear_vertical (hw : w = queryTimes top 0 t)
    (h : clearCuts F n b y w l) (h₀ : 0 ∉ F y) (ht : t ∉ F y)
    (hl : ∀ v ∈ w, cover n (marks b) y v → v ≤ r) :
    clearSpan F y r t := by
  intro u hu
  rcases eq_or_lt_of_le (show 0 ≤ u from bot_le) with h0 | h0
  · exact h0 ▸ h₀
  rcases eq_or_lt_of_le hu.2 with he | he
  · exact he.symm ▸ ht
  exact clear_last h (interior hw ⟨h0,he⟩)
    (fun v hv hv' => (hl v hv hv').trans hu.1) y (by simp)

end StripPath

end TetrominoDeposition.Cell
