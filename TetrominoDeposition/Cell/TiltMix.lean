/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.NearInterval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s x y w p z h e d b r t X Y Z m θ L R : ℝ}

lemma move_to_minimum (hv : ConvexOn ℝ univ v) (hs : 0 < s)
    (hp : p ∈ Icc (-a) a) (he : bestValue v a s X = objective v s X p)
    (hx : x ∈ Icc (-a) a) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : t*tiltLoss v a s X x ≤ h) :
    (1-t)*p+t*x ∈ nearSlopes v a s X h := by
  have hf := objective_convex hv hs X a
  have ht₀ := sub_nonneg.mpr ht'
  have ht₁ : 1-t+t = 1 := by ring
  have hi := hf.1 hp hx ht₀ ht ht₁
  have hc := hf.2 hp hx ht₀ ht ht₁
  simp only [smul_eq_mul] at hi hc
  refine ⟨hi,?_⟩
  unfold tiltLoss at hb
  rw [← he] at hc
  linarith

lemma scaled_distance {D E : ℝ} (hE : 0 ≤ E) (hh : 0 < h)
    (hb : |(1-h/(h+E))*p+h/(h+E)*x-((1-h/(h+E))*p+h/(h+E)*y)| ≤ D) :
    |x-y| * h ≤ D*(h+E) := by
  have he : 0 < h+E := by positivity
  rw [show (1-h/(h+E))*p+h/(h+E)*x-((1-h/(h+E))*p+h/(h+E)*y) =
    (x-y)*(h/(h+E)) by ring,abs_mul,abs_of_pos (div_pos hh he),
    ← mul_div_assoc,div_le_iff₀ he] at hb
  exact hb

end Chord

end TetrominoDeposition.Cell
