/-
Le Chen. Good pairs shared by two middle sites force them to be close. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Weights
public import TetrominoDeposition.Shells.Interior.WeightGreedy

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open scoped Classical

lemma weighted_cover (L R : Label) {k : ℕ} {a b c d : ℝ} {J : Set ℤ}
    (hk : 0 < k) (hl : L.Fits a b J k) (hr : R.Fits c d J k)
    (h : ℝ) (_hh : 0 < h) (Y : Set ℤ)
    (P : ℤ → Fin L.1 × Fin R.1 → Prop) (E : Fin L.1 × Fin R.1 → Prop)
    (hy : ∀ z ∈ Y, 1 ≤ ∑ i, if P z i then weights L R i else 0)
    (hgood : ∀ z ∈ Y, ∀ x ∈ Y, ∀ i, P z i → P x i → ¬ E i → |(z:ℝ)-x| ≤ h/2)
    (he : (∑ i, if E i then weights L R i else 0) < 1/2) : Covered (2*k*k) h Y := by
  have hw := weights_nonneg hl hr
  let Q := fun z i => P z i ∧ ¬ E i
  refine weight_greedy _ h Q Y (weights L R) hw ?_ ?_ ?_
  · push_cast
    linarith only [weights_total hk hl hr]
  · intro z hz
    have hu : (∑ i, if P z i then weights L R i else 0) ≤
        (∑ i, if Q z i then weights L R i else 0) +
        (∑ i, if E i then weights L R i else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases hp : P z i <;> by_cases hi : E i <;> simp [Q,hp,hi,hw]
    have hg : 1/2 ≤ ∑ i, if Q z i then weights L R i else 0 := by
      linarith only [hy _ hz,hu,he]
    refine hg.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : Q z i <;> simp [hi]
  · exact fun z hz x hx i hi hj => hgood z hz x hx i hi.1 hj.1 hi.2

end TetrominoDeposition.Shells.Interior
