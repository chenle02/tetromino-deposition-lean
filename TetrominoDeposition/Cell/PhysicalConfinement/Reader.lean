/-
Le Chen. The strip maximum is measurable and reads only the retained launches. Book,
Chapter 16 (E:tt-strip, E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.ReaderMaximum

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

open Reader

/-- On good records the countable reader has finite range over its
indices. The default is an actual candidate even for an empty strip. -/
theorem stripReader : StripReader := by
  intro t _ z v b ζ K _ _
  refine ⟨value t z v b ζ K, value_meas, ?_,
    fun _ _ hx hy he => value_same hx hy he⟩
  intro X hx
  let S := physicalStripValues X.1 (marks X.2) 0 t z v b ζ K
  have hs : S.Finite := finite_values hx
  obtain ⟨u,hu⟩ := hs.isCompact.exists_isGreatest ⟨-K,Or.inl rfl⟩
  have hb : ∀ j, candidate t z v b ζ K X j ≤ u := fun j => hu.2 (candidate_mem hx j)
  have he : value t z v b ζ K X = u := by
    refine le_antisymm (ciSup_le hb) ?_
    obtain ⟨j,hj⟩ := candidate_ge hx hu.1
    exact hj.trans (le_ciSup ⟨u, by rintro _ ⟨i,rfl⟩; exact hb i⟩ j)
  rw [he]
  exact hu

end TetrominoDeposition.Cell.PhysicalConfinement
