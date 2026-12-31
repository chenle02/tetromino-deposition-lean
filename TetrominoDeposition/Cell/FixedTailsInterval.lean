/-
Le Chen. First tails and fixed scale estimates on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTailsRescale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedTails

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
  {t s : Time} {v h K z c C : ℝ}

/-- If the real interval contains an integer, round its ends inward.
The empty case has zero violation probability. -/
lemma interval_le {B : ℝ → ℝ} {L u : ℝ} (hb : 0 < B t) (hL : 0 < L)
    (hk : 2*B t ≤ K) (hk' : K ≤ L*B t) (hu : 1 ≤ u/L)
    {R : ℝ} (hr : 0 ≤ R)
    (he : ∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ K/(1/B t) →
      P.real (testExcess N M v t (1/B t) K (u/L) i j) ≤ R) :
    P.real (intervalEvent N M v B t z u) ≤ R := by
  let i := ⌈z - B t ^ 2⌉
  let j := ⌊z + B t ^ 2⌋
  have hmem (y : ℤ) (hy : |(y:ℝ) - z| ≤ B t ^ 2) : y ∈ Icc i j := by
    obtain ⟨hl,hr'⟩ := abs_le.mp hy
    exact ⟨Int.ceil_le.mpr (by linarith),Int.le_floor.mpr (by linarith)⟩
  rcases (intervalEvent N M v B t z u).eq_empty_or_nonempty with hem|hne
  · rw [hem,measureReal_empty]; exact hr
  obtain ⟨_,_,_,_,y,_,hy,_,_⟩ := hne
  have hij := (hmem y hy).1.trans (hmem y hy).2
  have hd : (j:ℝ) - i ≤ K/(1/B t) := by
    rw [one_div,div_inv_eq_mul]
    have hj : (j:ℝ) ≤ z + B t ^ 2 := Int.floor_le _
    have hi : z - B t ^ 2 ≤ (i:ℝ) := Int.le_ceil _
    linarith only [hi,hj,mul_le_mul_of_nonneg_right hk hb.le]
  refine (measureReal_mono ?_).trans (he i j hij hd)
  rintro ω ⟨r,hr',x,y,q,hy,hq,hx⟩
  refine ⟨r,hr',y,hmem y hy,x,q,hq,?_⟩
  have hscale : u/L*K ≤ u*B t :=
    (mul_le_mul_of_nonneg_left hk' (zero_le_one.trans hu)).trans_eq (by field_simp)
  rw [show 1/B t/2 * |(x:ℝ) - y| = |(x:ℝ) - y| / (2*B t) by field_simp]
  exact hscale.trans_lt hx

end FixedTails

end TetrominoDeposition.Cell
