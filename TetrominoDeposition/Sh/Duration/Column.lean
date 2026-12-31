/-
Le Chen. Comparing physical height and twice the right anchor at one duration. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorDurationsTarget
public import TetrominoDeposition.Ring.VarianceDistance
public import TetrominoDeposition.Cell.FixedVarianceSquare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Duration

open Graphical
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma column_distance {F G : Ω → ℝ} (hF : MemLp F 2 P)
    (hd : MemLp (fun ω => G ω - F ω) 2 P) {K : ℝ}
    (hK : (∫ ω, (G ω - F ω)^2 ∂P) ≤ K) :
    let H := fun ω => 2 * max (G ω) (F ω)
    MemLp H 2 P ∧ |√(variance H P) - 2 * √(variance F P)| ≤ √(4 * K) := by
  intro H
  have hG : MemLp G 2 P := by
    simpa only [Pi.add_def, sub_add_cancel] using hd.add hF
  have hH : MemLp H 2 P := (hG.sup hF).const_mul 2
  have h₂ := hF.const_mul (2 : ℝ)
  refine ⟨hH,?_⟩
  have h := Ring.variance_distance hH h₂
  rw [variance_const_mul 2 F P, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at h
  apply h.trans
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 4))
  rw [← integral_const_mul]
  refine integral_mono (hH.sub h₂).integrable_sq (hd.integrable_sq.const_mul 4) ?_
  intro ω
  change (2 * max (G ω) (F ω) - 2 * F ω)^2 ≤ 4 * (G ω - F ω)^2
  rcases le_total (G ω) (F ω) with hf | hg
  · rw [max_eq_right hf, sub_self]
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg (G ω - F ω))
  · rw [max_eq_left hg]
    exact le_of_eq (by ring)

lemma anchor_sandwich {F : Ω → ℝ} {m C B : ℝ} (hB : 0 < B)
    (hF : AEMeasurable F P) (hi : Integrable (fun ω => (F ω - m)^2) P)
    (hu : (∫ ω, (F ω - m)^2 ∂P) ≤ C * B^2) :
    MemLp F 2 P ∧ (∫ ω, |F ω - ∫ z, F z ∂P| ∂P) ≤ √(variance F P) ∧
      √(variance F P) ≤ √C * B := by
  have hf := Cell.FixedVariance.lift_second hF hi
  refine ⟨hf,?_,?_⟩
  · exact Real.le_sqrt_of_sq_le (Cell.FixedVariance.dev_sq hf)
  · have hv : variance F P ≤ C * B ^ 2 := by
      rw [← variance_sub_const hF.aestronglyMeasurable m]
      exact (variance_le_expectation_sq
        (hF.aestronglyMeasurable.sub aestronglyMeasurable_const)).trans hu
    simpa only [Real.sqrt_mul' _ (sq_nonneg B), Real.sqrt_sq hB.le] using Real.sqrt_le_sqrt hv

end TetrominoDeposition.Sh.Duration
