/-
Le Chen. Sizes of the colour classes, including empty classes. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ColourMoment.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.ColourMoment

variable {L k : ℕ} [NeZero L]

lemma sizes (colour : ZMod L → Fin k) :
    let s := fun c => Finset.univ.filter (fun i => colour i = c)
    (∑ c, Real.sqrt (s c).card) ≤ Real.sqrt k * Real.sqrt L := by
  intro s
  have hc : (∑ c, ((s c).card : ℝ)) = L := by
    have ht := Finset.sum_fiberwise Finset.univ colour (fun _ => (1:ℝ))
    simpa only [s, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      ZMod.card] using ht
  have hs := Real.sum_sqrt_mul_sqrt_le (f := fun _ : Fin k => (1:ℝ))
    (g := fun c => ((s c).card : ℝ)) Finset.univ (fun _ => zero_le_one)
    (fun _ => Nat.cast_nonneg _)
  simpa only [hc, Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ, Fintype.card_fin] using hs

lemma normalize (L k : ℕ) [NeZero L] (h : ℝ) :
    2 * h * (Real.sqrt k * Real.sqrt L) / L = 2 * h * Real.sqrt ((k : ℝ) / L) := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  field_simp
  rw [Real.sq_sqrt hl.le]

end TetrominoDeposition.Ring.ColourMoment
