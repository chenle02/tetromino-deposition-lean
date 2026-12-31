/-
Le Chen. Summing the fourth norms over colours and dividing by the width. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ColourMoment.Sizes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.ColourMoment

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L k : ℕ} [NeZero L]

/-- This step permits arbitrary dependence across colours. -/
lemma average (colour : ZMod L → Fin k) (X : ZMod L → Ω → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    let s := fun c => Finset.univ.filter (fun i => colour i = c)
    (∀ c, MemLp (∑ i ∈ s c, X i) 4 P ∧
      lpNorm (∑ i ∈ s c, X i) 4 P ≤ 2 * h * Real.sqrt (s c).card) →
    let Y := fun ω => mean (fun i => X i ω)
    MemLp Y 4 P ∧ lpNorm Y 4 P ≤ 2 * h * Real.sqrt ((k : ℝ) / L) := by
  intro s hb Y
  let F := fun c => ∑ i ∈ s c, X i
  have hf : ∀ c ∈ Finset.univ, MemLp (F c) 4 P := fun c _ => (hb c).1
  have he : Y = fun ω => (∑ c, F c) ω / (L : ℝ) := by
    have ht : ∑ c, F c = ∑ i, X i := Finset.sum_fiberwise Finset.univ colour X
    rw [ht]
    funext ω
    rw [Finset.sum_apply]
    rfl
  rw [he]
  constructor
  · simpa only [div_eq_mul_inv] using
      (memLp_finsetSum' Finset.univ hf).mul_const (L : ℝ)⁻¹
  rw [lpNorm_fun_div_natCast (NeZero.ne L), ← normalize L k h]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
  calc
    _ ≤ ∑ c, lpNorm (F c) 4 P := lpNorm_sum_le hf (by norm_num)
    _ ≤ ∑ c, 2 * h * Real.sqrt (s c).card := Finset.sum_le_sum fun c _ => (hb c).2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sizes colour) (by positivity)

end TetrominoDeposition.Ring.ColourMoment
