/-
Le Chen. Spatial averaging on the ring. Book, Chapters 1 and 17.
-/
module

public import TetrominoDeposition.Ring.ModelTarget
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L]

/-- The run's own spatial mean is subtracted before taking expectation. -/
lemma widthSq_eq (h : Surface L) :
    widthSq h = mean (fun x => h x ^ 2) - mean h ^ 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hs (f : Surface L) : (∑ x, f x) = (L : ℝ) * mean f := by
    rw [mean, mul_div_cancel₀ _ hL]
  rw [widthSq, div_eq_iff hL]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  rw [hs h, hs (fun x => h x ^ 2)]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Surface L}

/-- Identical column laws suffice. No independence between columns is needed. -/
lemma integral_spatial_mean
    (hi : ∀ x, Integrable (fun ω => H ω x) P)
    (hd : ∀ x, IdentDistrib (fun ω => H ω x) (fun ω => H ω 0) P P) :
    Integrable (fun ω => mean (H ω)) P ∧
      (∫ ω, mean (H ω) ∂P) = ∫ ω, H ω 0 ∂P := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  unfold mean
  refine ⟨(integrable_finsetSum _ (fun x _ => hi x)).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun x _ => hi x]
  have he : (∑ x, ∫ ω, H ω x ∂P) = ∑ _x : ZMod L, ∫ ω, H ω 0 ∂P :=
    Finset.sum_congr rfl fun x _ => (hd x).integral_eq
  rw [he, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hL]

/-- Both clocks use the same decomposition of the column variance. -/
theorem statistics_of_rotation [IsProbabilityMeasure P] (hH : Measurable H)
    (hr : ∀ d, IdentDistrib (rotate d ∘ H) H P P)
    (h2 : ∀ x, MemLp (fun ω => H ω x) 2 P) : Statistics P H := by
  have hd (x : ZMod L) : IdentDistrib (fun ω => H ω x) (fun ω => H ω 0) P P := by
    simpa only [comp_def, rotate, zero_add] using
      (hr x).comp (u := fun h : Surface L => h 0) (measurable_pi_apply _)
  have hm : MemLp (mean ∘ H) 2 P := by
    have hs : MemLp (fun ω => ∑ x, H ω x) 2 P :=
      memLp_finsetSum _ fun x _ => h2 x
    simpa only [comp_def, mean, div_eq_mul_inv] using hs.mul_const (L : ℝ)⁻¹
  have hm2 : Integrable (fun ω => mean (H ω) ^ 2) P := hm.integrable_sq
  have em := (integral_spatial_mean (H := H) (fun x => (h2 x).integrable one_le_two) hd).2
  obtain ⟨hs, es⟩ := integral_spatial_mean (H := fun ω x => H ω x ^ 2)
    (fun x => (h2 x).integrable_sq) (fun x => (hd x).sq)
  refine ⟨hH, hr, h2, hm, ?_, ?_⟩
  · simp only [comp_def, widthSq_eq]
    exact hs.sub' hm2
  · rw [variance_eq_sub (h2 0), variance_eq_sub hm]
    change (∫ ω, H ω 0 ^ 2 ∂P) - (∫ ω, H ω 0 ∂P) ^ 2 =
      (∫ ω, widthSq (H ω) ∂P) +
        ((∫ ω, mean (H ω) ^ 2 ∂P) - (∫ ω, mean (H ω) ∂P) ^ 2)
    simp_rw [widthSq_eq]
    rw [integral_sub hs hm2, es, em]
    ring

end TetrominoDeposition.Ring
