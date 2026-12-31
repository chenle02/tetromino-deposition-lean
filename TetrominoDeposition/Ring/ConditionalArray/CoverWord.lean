/-
Le Chen. Extending one-interval estimates to the lifts of two periods. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.CoverScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {L : ℕ} {W : List (Letter L)} {m E E' w : ℝ} {j : ℕ}

/-- Flat height and an actual lifted return, simultaneously on [0,2L]. -/
def whole (W : List (Letter L)) (m E : ℝ) : Prop :=
  ∀ x : ℤ, |(x:ℝ)-L| ≤ L →
    run W 0 (x : ZMod L) - m ≤ E ∧ ∃ q V, traceRing W x x q V ∧ m-E ≤ (q:ℝ)

lemma whole_of_bins (hw : 0 < w) (hL : (L:ℝ) ≤ 2^j*w^2) (he : E ≤ E')
    (h : ∀ i < Box.binCount 1 j,
      controlled (binCentre L 1 L (w^2) i) w m E W) :
    whole W m E' := by
  intro x hx
  obtain ⟨i,hi,hx'⟩ := bin_cover le_rfl (sq_pos_of_pos hw) hL
    (show |(x:ℝ)-L| ≤ 1*(L:ℝ) by simpa using hx)
  obtain ⟨hr,hu⟩ := h i (Finset.mem_range.mp hi)
  obtain ⟨q,⟨V,path,_⟩,hq⟩ := hr x hx'
  exact ⟨(hu x hx').trans he,q,V,path,(sub_le_sub_left he _).trans hq⟩

lemma whole.raise (h : whole W m E) (he : E ≤ E') : whole W m E' := by
  intro x hx
  obtain ⟨hu,q,V,path,hq⟩ := h x hx
  exact ⟨hu.trans he,q,V,path,(sub_le_sub_left he _).trans hq⟩

end TetrominoDeposition.Ring.Passages
