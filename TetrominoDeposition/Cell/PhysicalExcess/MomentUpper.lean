/-
Le Chen. Uniform upper tail of the tilted score from B09. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.MomentCut
public import TetrominoDeposition.Cell.PhysicalExcess.MomentMarkov

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The coefficient of the normalized score in the bin exponent grows at least
linearly in the piece count. The threshold K is chosen before this count. -/
lemma tilt_upper_tail (hm : MarkedClocks α P N M)
    {v h a b B C C₁ θ K z : ℝ} {m : ℕ} {t : Time}
    (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (hB : 0 < B)
    (hC : 0 < C) (h₁ : 0 < C₁) (hθ : 0 < θ)
    (hK : 2 + C₁ ≤ θ*a*K) (hm' : 1 ≤ m) (hz : 1 ≤ z)
    (hr : a*m ≤ h*B^2/b)
    (hbin : ∃ H : Ω → ℝ, Measurable H ∧
      (∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) (marks (M ω)) 0 t v B (h*B) 0 → u ≤ H ω) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ/(b/B))*H ω)) ∂P) ≤ ENNReal.ofReal (C*m*C₁^m)) :
    P.real {ω | z*K < tilted N M v h B t 0 ω} ≤ C * Real.exp (-z) := by
  obtain ⟨H,hmeas,hdom,hexp⟩ := hbin
  have hk : 0 < K := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hK)
    (mul_pos hθ ha).le
  have hscale : θ*a*m ≤ θ/(b/B)*(h*B) := by
    calc
      _ = θ*(a*m) := mul_assoc _ _ _
      _ ≤ θ*(h*B^2/b) := mul_le_mul_of_nonneg_left hr hθ.le
      _ = _ := by field_simp
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (θ*a*m*(z*K)))
  refine le_trans (bin_markov (by positivity : 0 ≤ C*m*C₁^m) hmeas ?_ hexp)
    (bin_prefactor hC h₁ hm' hz hK)
  filter_upwards [search_event hm.1,hdom] with ω hω hd hw
  have hu := tilt_le_bin (N := N) (M := M) (ω := ω) hω.1 hh hB hd
  have hz' := zero_le_one.trans hz
  calc
    _ ≤ θ/(b/B)*(h*B)*(z*K) := mul_le_mul_of_nonneg_right hscale (mul_nonneg hz' hk.le)
    _ = θ/(b/B)*(h*B*(z*K)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (le_of_lt hw) (mul_pos hh hB).le).trans hu) (by positivity)

end TetrominoDeposition.Cell.PhysicalExcess
