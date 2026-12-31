/-
Le Chen. Transfer the uniform moment estimate and the overrun at each grid point. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.JoinProof
public import TetrominoDeposition.Cell.PhysicalExcess.Normalize

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean with the denominator linear in time. -/
def avg (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ)
    (h : ℝ) (t : Time) : ℝ :=
  ∫ ω, scaled N M (v 0) h (kappa v h) t 0 ω ∂P

/-- Control required at a duration to telescope means and then test routes. -/
structure Ready (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (v B : ℝ → ℝ) (h C η : ℝ) (t : Time) : Prop where
  time : 0 < (t:ℝ)
  gain : 0 < kappa v h
  norm : 0 < h * (B t)^2
  lower : h * (B t)^2 ≤ (t:ℝ) * kappa v h
  upper : (t:ℝ) * kappa v h ≤ (1+η) * (h * (B t)^2)
  mem : MemLp (scaled N M (v 0) h (kappa v h) t 0) 2 P
  square : (∫ ω, scaled N M (v 0) h (kappa v h) t 0 ω ^ 2 ∂P) ≤ C^2
  bounds : -C ≤ avg P N M v h t ∧ avg P N M v h t ≤ 1

variable {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
  {N : Ω → Counts} {M : Ω → Bits} {v B : ℝ → ℝ}
  {C h η δ : ℝ} {s t : Time} {m : ℕ}

lemma ready_step (hm : MarkedClocks α P N M)
    (hc : 0 < C) (hη : 0 < η) (hη' : η ≤ 1) (hn : 1 ≤ m)
    (ht : (t:ℝ) = (m:ℝ) * (s:ℝ))
    (h₁ : Ready P N M v B h C η s) (h₂ : Ready P N M v B h C η t)
    (he : 2 * (δ / 8 + C / Real.sqrt m) + η ≤ δ) :
    0 ≤ avg P N M v h t - avg P N M v h s ∧
    (avg P N M v h t - avg P N M v h s ≤ δ / 8 →
      (∫ ω, max (tilted N M (v 0) h (B t) t 0 ω - 1) 0 ∂P) ≤ δ) := by
  obtain ⟨hnn,hjoin⟩ := joined_overrun hm h₁.time h₁.gain hn ht hc h₁.mem h₁.square h₁.bounds.2
  refine ⟨hnn, fun hgap => ?_⟩
  refine (tilted_overrun hm hη hη' h₂.norm h₂.lower h₂.upper).trans ?_
  unfold avg at hgap
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (hjoin.trans (add_le_add hgap le_rfl)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl) he

end TetrominoDeposition.Cell.PhysicalExcess
