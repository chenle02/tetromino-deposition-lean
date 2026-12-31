/-
Le Chen. Free-end majorant from the modulus at unit displacement price. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.DriftGeometry

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

variable {n : Counts} {a : Marks} {w t : Time} {v₀ z b ζ K H Y : ℝ}

/-- At the ordinary output cut the displacement term vanishes. -/
lemma free_objective (h : ∀ u : ℝ, u ∈ modObjSet n a w t v₀ b 1 z → u ≤ H)
    (x y q : ℤ) (hw : q ∈ weightsAt n a w (w + t) x y) (hy : |(y:ℝ) - z| ≤ b^2) :
    ((q:ℝ) - (t:ℝ)*v₀)/b ≤ H := by
  obtain ⟨cs,hr⟩ := hw
  exact h _ ⟨x,y,q,cs,w+t,false,y,hr,hy,⟨le_self_add,le_rfl⟩,output_cut hr,by simp⟩

lemma strip_under_free (hζ : ζ < 1/8)
    (h : ∀ u : ℝ, u ∈ modObjSet n a w t v₀ b 1 z → u ≤ H)
    (hs : IsGreatest (physicalStripValues n a w t z v₀ b ζ K) Y) :
    -K ≤ Y ∧ Y ≤ max (-K) H := by
  refine ⟨hs.2 (mem_insert _ _),?_⟩
  rcases hs.1 with rfl|⟨x,y,q,cs,hr,hm,rfl⟩
  · exact le_max_left _ _
  · refine le_max_of_le_right (free_objective h x y q ⟨cs,hr⟩ ((strip_start hr hm).trans ?_))
    exact mul_le_of_le_one_left (sq_nonneg b) (by linarith)

end TetrominoDeposition.Cell.PhysicalConfinement
