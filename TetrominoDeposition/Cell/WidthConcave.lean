/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.WidthBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {A B a u w x y z ω c h s t e d p k X Y : ℝ}

lemma allowed_mix {b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hs : p+b = 1)
    (hx : X ∈ allowed v a s w e) (hy : Y ∈ allowed v a s w d) :
    p*X+b*Y ∈ allowed v a s w (p*e+b*d) := by
  intro x h
  linarith [mul_le_mul_of_nonneg_left (hx x h) hp,mul_le_mul_of_nonneg_left (hy x h) hb,
    congrArg (fun l : ℝ => l*(s*(v x-v w))) hs]

lemma width_concave (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) :
    ConcaveOn ℝ (Ioi 0) (width v a s w) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy p b hp hb hs'
  have he : 0 < p*x+b*y := (convex_Ioi (𝕜:=ℝ) (0:ℝ)) hx hy hp hb hs'
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hf hw hs hx
  obtain ⟨hl',hr'⟩ := allowed_endpoints hv hf hw hs hy
  have hh := width_pair hv hf hw hs he (allowed_mix hp hb hs' hl.1 hl'.1)
    (allowed_mix hp hb hs' hr.1 hr'.1)
  simp only [smul_eq_mul]
  unfold width at *
  linarith

end Chord

end TetrominoDeposition.Cell
