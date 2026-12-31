/-
Le Chen. Common variance and fourth moment bounds for the Poisson table. Book P:rc-poisson,
Chapter 17, and the transfer to fixed count.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Target
public import TetrominoDeposition.Ring.EarlyLower.Moments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.PoissonEstimates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The scale d is in units of standard deviation. -/
def moment (P : Measure Ω) (X : Ω → ℝ) (d k K : ℝ) : Prop :=
  let X₀ := fun ω => X ω - ∫ ξ, X ξ ∂P
  MemLp X 2 P ∧ MemLp X₀ 4 P ∧ Crossover.bounds k K (variance X P) (d^2) ∧ lpNorm X₀ 4 P ≤ K*d

lemma moment_of_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {d k K c C : ℝ} (hx : MemLp X 2 P)
    (hf : MemLp (fun ω => X ω - ∫ ξ, X ξ ∂P) 4 P)
    (hl : c*d ≤ Real.sqrt (variance X P))
    (hu : lpNorm (fun ω => X ω - ∫ ξ, X ξ ∂P) 4 P ≤ C*d)
    (hc : 0 ≤ c) (hk : k ≤ c^2) (hK : C^2 ≤ K) (hC : C ≤ K) (hd : 0 ≤ d) :
    moment P X d k K := by
  have h4 := (Early.centre_fourth (X := X) (∫ ξ, X ξ ∂P) (C*d) hf hu).1
  have hv := (Early.second_fourth h4).2.trans hu
  refine ⟨hx, hf, ⟨?_, ?_⟩, hu.trans (mul_le_mul_of_nonneg_right hC hd)⟩
  · have h := pow_le_pow_left₀ (mul_nonneg hc hd) hl 2
    rw [mul_pow, Real.sq_sqrt (variance_nonneg X P)] at h
    exact (mul_le_mul_of_nonneg_right hk (sq_nonneg d)).trans h
  · have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
    rw [Real.sq_sqrt (variance_nonneg X P), mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg d))

lemma mean_scale (L : ℕ) (W : ℝ) :
    (W / Real.sqrt (L : ℝ))^2 = W^2 / (L : ℝ) := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg L)]

lemma late_scale {L : ℕ} {B : ℝ → ℝ} {T t : ℝ}
    (hmatch : (B T)^2 = (L : ℝ)) (hr : 0 ≤ t/T) :
    (B T * Real.sqrt (t/T))^2 = (L : ℝ)*t/T := by
  rw [mul_pow, hmatch, Real.sq_sqrt hr, mul_div_assoc]

end TetrominoDeposition.Ring.PoissonEstimates
