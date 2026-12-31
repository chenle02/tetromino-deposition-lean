/-
Le Chen. L:full-gain, the two moments and the variance. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.FullGain.Deficit
public import TetrominoDeposition.FiniteRing.FullGain.Moments

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Gain

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L} {p : Shape}

lemma variance_limit (ha : Admissible L μ) (hp : ExceptionalShape L p) (hs : OnlyShape μ p)
    (hz : IID P (letterLaw L μ) Z) :
    let h : ℝ := pieceHeight (p,false)
    let w : ℝ := Landing.width (p,false)
    Tendsto (fun n : ℕ => variance (originColumn Z n) P) atTop
      (𝓝 (h ^ 2 * (1 - w / L) / (w / L) ^ 2)) := by
  intro h w
  let D := fun n ω => deficit p n (height (Z ω) n)
  let A := fun n => ∫ ω, D n ω ∂P
  let B := fun n => ∫ ω, D n ω ^ 2 ∂P
  have i (n : ℕ) : Integrable (D n) P := prefix_integrable hz n (deficit p n)
  have i₂ (n : ℕ) : Integrable (fun ω => D n ω ^ 2) P :=
    prefix_integrable hz n (fun f => deficit p n f ^ 2)
  have hA (n : ℕ) : A (n+1) = (1-w/L) * (A n + h) := by
    refine (update ha hp hs hz n id rfl).trans ?_
    change (1-w/L) * (∫ ω, D n ω + h ∂P) = _
    rw [integral_add (i n) (integrable_const h), integral_const, probReal_univ, one_smul]
  have hB (n : ℕ) : B (n+1) = (1-w/L) * (B n + 2*h*A n + h^2) := by
    refine (update ha hp hs hz n (fun x => x^2) (by simp)).trans ?_
    change (1-w/L) * (∫ ω, (D n ω + h)^2 ∂P) = _
    have eq (ω : Ω) : (D n ω + h)^2 = D n ω ^ 2 + 2*h*D n ω + h^2 := by ring
    simp_rw [eq]
    have ij := (i n).const_mul (2*h)
    have ik : Integrable (fun ω => D n ω ^ 2 + 2*h*D n ω) P := (i₂ n).add ij
    rw [integral_add ik (integrable_const (h^2)), integral_add (i₂ n) ij,
        integral_const_mul, integral_const, probReal_univ, one_smul]
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hw : 0 < w := by
    exact Nat.cast_pos.mpr (show 0 < Landing.width (p,false) by unfold Landing.width; omega)
  have hu : w / L ≤ 1 := (div_le_one hL).mpr (Nat.cast_le.mpr (fit ha hs).le)
  refine (moments (div_pos hw hL) hu hA hB).2.congr' (Eventually.of_forall fun n => ?_)
  have hX : MemLp (originColumn Z n) 2 P :=
    (statistics_fixed (wordDynamics ha.1) ha hz n).2.2.1 0
  have hD : MemLp (D n) 2 P := (memLp_const ((n:ℝ) * h)).sub hX
  exact (variance_eq_sub hD).symm.trans
    (variance_const_sub hX.aestronglyMeasurable ((n:ℝ) * h))

end TetrominoDeposition.FiniteRing.Gain
