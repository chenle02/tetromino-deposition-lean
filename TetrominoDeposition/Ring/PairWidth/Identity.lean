/-
Le Chen. The deterministic and expected pair identities. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairWidth.Target
public import TetrominoDeposition.Ring.Spatial

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.PairWidth

variable {L : ℕ} [NeZero L]

/-- Both orders are kept in the double sum. -/
lemma identity (h : Surface L) :
    widthSq h = (∑ x, ∑ y, (h x - h y)^2) / (2 * (L : ℝ)^2) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [widthSq_eq]
  simp only [mean, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  field_simp
  ring

/-- The column moment hypothesis suffices to exchange both finite sums
with expectation, even without rotational symmetry. -/
lemma expected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Surface L} (hH : ∀ x, MemLp (fun ω => H ω x) 2 P) :
    (∫ ω, widthSq (H ω) ∂P) =
      (∑ x, ∑ y, ∫ ω, (H ω x - H ω y)^2 ∂P) / (2 * (L : ℝ)^2) := by
  have hi (x y : ZMod L) : Integrable (fun ω => (H ω x - H ω y)^2) P :=
    ((hH x).sub (hH y)).integrable_sq
  have hj (x : ZMod L) : Integrable (fun ω => ∑ y, (H ω x - H ω y)^2) P :=
    integrable_finsetSum _ (fun y _ => hi x y)
  simp_rw [identity]
  rw [integral_div, integral_finsetSum _ fun x _ => hj x]
  exact congrArg (fun t : ℝ => t / (2 * (L : ℝ)^2))
    (Finset.sum_congr rfl (fun x _ => integral_finsetSum _ fun y _ => hi x y))

end TetrominoDeposition.Ring.PairWidth
