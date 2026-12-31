/-
Le Chen. A2 (AffineEnds), part 1: a reachable pair bounds the evolved profile. Book, Chapter
14 (the upper error, pointwise).
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
public import TetrominoDeposition.Cell.RealMaximum
public import TetrominoDeposition.Cell.PassageValue
public import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

namespace Rays.Ends

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

lemma physical_zero : X.physical 0 = 0 := by
  simp [Diagram.physical]

lemma slab_zero (T : ℝ) : (X.slab 0 T).val = (0, X.physical T) := by
  simp [Diagram.slab, moveWindow, initialWindow, physical_zero]

/-- At a reachable pair (x, y) over the sticky slab (0, T], the evolved
profile at y is at least the initial height at x plus the score. -/
lemma evolveAt_ge {ω : Ω} (hn : good (X.N ω)) (e T : ℝ) (P : Profile ℝ)
    {x y : ℤ} {q : ℝ} (h : X.HasScore 0 T e x y ω q) :
    P x + q ≤ evolveAt X e T P ω y := by
  obtain ⟨k, hk, rfl⟩ := h
  rw [slab_zero] at hk
  dsimp only at hk
  obtain ⟨cs, hr⟩ := ((passage_coe hn zero_le).mp hk).1
  set h₀ : Profile ℝ := fun i => (P i + e * i) / X.d
  have hle : offer h₀ (cs, x, k) ≤ flow realStep (X.N ω) (marks (X.B ω)) 0 h₀ (X.physical T) y :=
    (profile_max hn h₀).2 (Set.mem_image_of_mem _ hr)
  have hd := X.d_pos
  simp only [offer, h₀] at hle
  have := mul_le_mul_of_nonneg_left hle hd.le
  rw [mul_add, mul_div_cancel₀ _ hd.ne'] at this
  simp only [evolveAt, Diagram.evolve]
  linarith

end Rays.Ends

end TetrominoDeposition.Speed
