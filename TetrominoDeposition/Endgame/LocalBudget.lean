/-
Le Chen. Multiplying by four times the larger height bound leaves a distance penalty. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalEventTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*}
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}
  {w : Ω × Profile ℝ}

def band (A : ℝ) := 5*A^2+1

lemma band_one (A : ℝ) : 1 ≤ band A := by unfold band; nlinarith [sq_nonneg A]

lemma pay_distance {b u d : ℝ} (_hA : 1 ≤ A) (hb : 1 ≤ b) (ha : b ≤ A*B)
    (hz : 1 ≤ z) (hd : 0 ≤ d) (hu : u + d/(2*b) ≤ z*b) :
    4*A*B*u + 2*d ≤ 4*A^2*z*B^2 := by
  have hh : u + d/(2*(A*B)) ≤ z*(A*B) :=
    (add_le_add le_rfl (div_le_div_of_nonneg_left hd (by positivity)
      (by linarith only [ha] : 2*b ≤ 2*(A*B)))).trans (hu.trans
        (mul_le_mul_of_nonneg_left ha (by positivity)))
  have hpos : 0 < A*B := by linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)] at hh
  linarith only [hh]

lemma later_cost (hA : 1 ≤ A) (ht : Sized D A t) (hz : 1 ≤ z)
    (hw : Safe D A t s y z w) {u : Time} {i j : ℤ} (hu : u ≤ s)
    (hj : j ∈ weightsAt (D.N w.1) (marks (D.A w.1)) u s i y) :
    4*A*D.B t * ((j:ℝ) - ((s:ℝ)-u)*D.v + (w.2 i - w.2 y)) + distance i y ≤
      band A * z * D.width t := by
  have hp := pay_distance hA ht.2.2.1 ht.2.2.2 hz
    (show 0 ≤ distance i y from abs_nonneg _)
    (u := (j:ℝ) - ((s:ℝ)-u)*D.v)
    (le_of_not_gt fun h => hw.2.2.1 ⟨u,hu,i,j,hj,h⟩)
  have hb := ht.1
  have hx := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity :
    0 ≤ 4*A*D.B t)).trans (hw.2.1 i)
  unfold band LocalData.width
  linarith only [hp,hx,show 0 ≤ A^2*z*D.B t^2 by positivity]

end TetrominoDeposition.Endgame
