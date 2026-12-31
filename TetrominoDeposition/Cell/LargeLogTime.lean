/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SpreadCutoff

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

lemma log_allowance (hc : 0 < c) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, 1 ≤ Real.log (2+t) ∧ Real.log (2+t)^2 < c*t := by
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero
  obtain ⟨a,ha⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hc))
  refine ⟨max 2 (max (Real.exp 1) a),?_⟩
  intro t ht'
  obtain ⟨h₂,ht''⟩ := max_le_iff.mp ht'
  obtain ⟨he,hx⟩ := max_le_iff.mp ht''
  have hh : Real.log (2+t)^2 / (1*(2+t) + -2) < c := ha (2+t) (by linarith)
  rw [show 1*(2+t) + -2 = t by ring] at hh
  refine ⟨?_,(div_lt_iff₀ (by linarith : 0 < t)).mp hh⟩
  exact (Real.le_log_iff_exp_le (by linarith : 0 < 2+t)).mpr (by linarith)

lemma remove_one {ℓ t : ℝ} (hL : 0 ≤ L) (h : c*d*t ≤ 6*(1+L)^4*ℓ^2)
    (ht : ℓ^2 < c*d/96*t) : c*d/96*t ≤ L^4*ℓ^2 := by
  have hl : 1 ≤ L := by
    by_contra! hh
    have he : (1+L)^4 ≤ (2:ℝ)^4 := by gcongr; linarith
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg ℓ)]
  have he : (1+L)^4 ≤ (2*L)^4 := by gcongr; linarith
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg ℓ)]

end Competition

end TetrominoDeposition.Cell
