/-
Le Chen. Original differences and fourth moments under a flag. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripMarkedMaximum
public import TetrominoDeposition.Cell.StripSiblingsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripMarked

variable {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma difference_int {α : unitInterval} (hc : MarkedClocks α ρ frames flags)
    {l : Time} {v : SlideList} {W : ℕ} {B : ℝ} {Z : Counts × Bits → ℝ}
    (a : Time) (hv : endsBy v l) (hW : 0 < W) (hB : 0 ≤ B) (hm : Measurable Z)
    (hb : ∀ᵐ f ∂ρ, |Z (frames f,flags f)| ≤ 2*B) (L : ℕ) (i : ℤ) :
    Integrable (filmDiff ρ a l v W L Z i) ρ := by
  obtain ⟨hd,hs⟩ := StripSiblings.moments hc a hv hW hB hm hb L
  have hu := StripIntegral.from_sections (B := B) (refreshChild_mp hc a l v) (hd i)
    (hs.mono fun _ hf => (hf.1 i).2.1)
  exact (integrable_const (4*B)).mono' (hd i).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hu)

omit [IsProbabilityMeasure ρ] in
lemma scale_mean {F : Set Film} {A C π z : ℝ} {n : ℕ}
    (hf : ρ.real F ≤ C*π) (ha : 1 ≤ A)
    (h : z ≤ ρ.real F * (2*n*A^(-(65:ℝ)))) :
    z ≤ 2*C*π*n*A^(-(65:ℝ)) := by
  exact (h.trans (mul_le_mul_of_nonneg_right hf (by positivity))).trans (le_of_eq (by ring))

omit [IsProbabilityMeasure ρ] in
lemma scale_fourth {F : Set Film} {B C π z : ℝ}
    (hf : ρ.real F ≤ C*π) (h : z ≤ 96 * ρ.real F * B^4) :
    z ≤ 96*C*π*B^4 := by
  rw [mul_assoc (96:ℝ) C π]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (by norm_num)) (by positivity))

end StripMarked

end TetrominoDeposition.Cell
