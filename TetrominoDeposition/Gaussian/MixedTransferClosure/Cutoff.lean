/-
Le Chen. A fourth-moment cutoff for a product of two increments. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedTransferClosure.Bonds
public import TetrominoDeposition.Gaussian.MixedTransferClosure.Fourth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Gaussian.Transfer

open Graphical Cell

variable {m : ℕ}

/-- When the sum of the oscillations exceeds q, its square is bounded
using fourth moments. On the other event pay q times the total variation. -/
lemma Test.cutoff (a : Test m) (X Y : Profile ℝ) {q : ℝ} (hq : 0 < q) :
    |a.prod X - a.prod Y| ≤ q * variation m X Y +
      4 / q^2 * (oscillation m 0 X ^ 4 + oscillation m 0 Y ^ 4) := by
  let x := oscillation m 0 X
  let y := oscillation m 0 Y
  have hR := variation_nonneg m X Y
  rcases le_total (x+y) q with h|h
  · have h1 := a.prod_move (X := X) (Y := Y) fun i hi => variation_bound X Y hi
    exact h1.trans ((mul_le_mul_of_nonneg_right h hR).trans
      (le_add_of_nonneg_right (by positivity)))
  · refine (abs_sub _ _).trans ((add_le_add (a.prod_bound X) (a.prod_bound Y)).trans
      (le_add_of_nonneg_of_le (mul_nonneg hq.le hR) ?_))
    change x^2 + y^2 ≤ 4 / q^2 * (x^4 + y^4)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
    calc
      _ ≤ (x^2 + y^2) * (x+y)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le h 2) (by positivity)
      _ ≤ (x^2 + y^2) * (2*(x^2 + y^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (x-y)]) (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (x^2 - y^2)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → Profile ℝ} {K L A q : ℝ}

/-- The two laws are compared on one probability space, with no
independence between them and no supremum inside the first moment. -/
lemma Test.compare (a : Test m) (hx : Fourth P X m K) (hy : Fourth P Y m L)
    (h : ∀ i, Integrable (fun ω => jump (X ω) (Y ω) i) P ∧
      (∫ ω, jump (X ω) (Y ω) i ∂P) ≤ A) (hq : 0 < q) :
    |(∫ ω, a.prod (X ω) ∂P) - (∫ ω, a.prod (Y ω) ∂P)| ≤
      q * (m * (A + A)) + 4 / q^2 * (K * (m : ℝ)^2 + L * (m : ℝ)^2) := by
  obtain ⟨hr, hb⟩ := variation_cost m h
  have hi := hr.const_mul q
  have hj := (hx.finite.add hy.finite).const_mul (4 / q^2)
  have g := (a.integrable hx).sub (a.integrable hy)
  rw [← integral_sub (a.integrable hx) (a.integrable hy)]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono g.abs (hi.add hj) (fun ω => a.cutoff (X ω) (Y ω) hq)).trans ?_)
  refine (integral_add hi hj).trans_le ?_
  rw [integral_const_mul, integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hb hq.le)
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (integral_add hx.finite hy.finite).trans_le (add_le_add hx.bound hy.bound)

end TetrominoDeposition.Gaussian.Transfer
