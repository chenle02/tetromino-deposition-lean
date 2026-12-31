/-
Le Chen. Cost of retained strip visits on the common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCostIntegral

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord StripHits

namespace StripCost

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A S C π : ℝ} {p n K : ℕ} {U F : Set Ω} {E : ℤ → Set Ω}
  {D : Fin n → ℤ → Ω → ℝ} {i : Fin n}

omit [IsProbabilityMeasure P] in
lemma aggregate {f : Fin p → Fin n → Ω → ℝ} {x y : Fin p → Fin n → ℝ}
    {u v w b : ℝ} (hi : ∀ a i, Integrable (f a i) P)
    (h : ∀ a i, u * (∫ ω in U, f a i ω ∂P) ≤ v * x a i + w * y a i + b) :
    u * (∫ ω in U, ∑ a, ∑ i, f a i ω ∂P) ≤
      v * (∑ a, ∑ i, x a i) + w * (∑ a, ∑ i, y a i) + (p:ℝ)*n*b := by
  have hi' (a i) : Integrable (f a i) (P.restrict U) := (hi a i).integrableOn
  have he (a) := integral_finsetSum Finset.univ (fun i _ => hi' a i)
  have ht := integral_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun i _ => hi' a i
  rw [ht]
  simp_rw [he]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => h a i
  rw [mul_comm (p:ℝ) (n:ℝ)]
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hh

end StripCost

end TetrominoDeposition.Cell
