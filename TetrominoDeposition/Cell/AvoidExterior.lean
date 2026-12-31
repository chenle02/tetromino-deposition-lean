/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidSpanTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

lemma exterior_ring (he : sameExterior T F X Y)
    (hr : r ∈ Ioc 0 T) (ho : r ∉ F y) (h : ring X.1 y r) :
    ring Y.1 y r ∧ cell (X.2 (y,leftLim (X.1 y) r)) =
      cell (Y.2 (y,leftLim (Y.1 y) r)) := by
  have hp := (he y r hr ho (cell (X.2 (y,leftLim (X.1 y) r)))).mp ⟨h,rfl⟩
  exact ⟨hp.1,hp.2.symm⟩

lemma sameExterior.symm (he : sameExterior T F X Y) : sameExterior T F Y X :=
  fun z t ht ho g => (he z t ht ho g).symm

lemma exterior_avoid (he : sameExterior T F X Y) (ht : t ≤ T)
    (h : avoids F X.1 X.2 top t y l) : avoids F Y.1 Y.2 top t y l := by
  induction l generalizing top t y with
  | nil =>
    rw [avoids] at h ⊢
    refine ⟨h.1,fun r hr hr' => ?_⟩
    have hrt := query_upper hr
    exact h.2 _ hr (exterior_ring he.symm ⟨hrt.1,hrt.2.trans ht⟩
      (h.1 r ⟨bot_le,hrt.2⟩) hr').1
  | cons c l ih =>
    rw [avoids] at h ⊢
    obtain ⟨r,hr,hx,hlast,hc,hspan,hrest⟩ := h
    have hrt := query_upper hr
    obtain ⟨hy,heq⟩ := exterior_ring he ⟨hrt.1,hrt.2.trans ht⟩
      (hspan r ⟨le_rfl,hrt.2⟩) hx
    refine ⟨r,hr,hy,?_,heq ▸ hc,hspan,ih (hrt.2.trans ht) hrest⟩
    intro s hs hs'
    by_contra! hlt
    have hst := query_upper hs
    have hsx := exterior_ring he.symm ⟨hst.1,hst.2.trans ht⟩
      (hspan s ⟨hlt.le,hst.2⟩) hs'
    exact hlt.not_ge (hlast _ hs hsx.1)

end Chord

end TetrominoDeposition.Cell
