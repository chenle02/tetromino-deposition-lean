/-
Le Chen. P:sh-chord B2. A single count for the two slow-piece conditions. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Entropy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

variable {r v M C p δ A : ℝ} {k : ℕ}

/-- A success requires both a small displacement and an ordinary reward above the cut. -/
def ticket (v M r δ A : ℝ) (i q : ℤ) :=
  if (i:ℝ) / r ≤ 1 - δ/2 ∧ -2*A ≤ ((q:ℝ) - r*v)/M then (1:ℝ) else 0

lemma ticket_mono (v r δ A : ℝ) (hM : 0 < M) (i : ℤ) : Monotone (ticket v M r δ A i) := by
  intro q q' h
  by_cases hs : (i:ℝ)/r ≤ 1-δ/2 ∧ -2*A ≤ ((q:ℝ)-r*v)/M
  · have hs' : (i:ℝ)/r ≤ 1-δ/2 ∧ -2*A ≤ ((q':ℝ)-r*v)/M :=
      ⟨hs.1,hs.2.trans (by gcongr)⟩
    rw [ticket,ticket,ite_eq_left hs,ite_eq_left hs']
  · rw [ticket,ite_eq_right hs]
    unfold ticket
    split <;> norm_num

lemma tally_piece (hp : p ≤ 1-δ) (hδ : 0 < δ) (hA : 0 < A) (x u : ℝ) :
    u + -A * (x-p) ≤ max u 0 + A * max (|x|-1) 0 - A * (δ/2) +
      2*A * lit (if x ≤ 1-δ/2 ∧ -2*A ≤ u then 1 else 0) := by
  have hx : -1 - max (|x|-1) 0 ≤ x := by
    linarith [neg_le_abs x,le_max_left (|x|-1) (0:ℝ)]
  have h₁ := mul_le_mul_of_nonneg_left hp hA.le
  have h₂ := mul_le_mul_of_nonneg_left hx hA.le
  have h₃ := mul_nonneg hA.le hδ.le
  have h₄ := mul_nonneg hA.le (le_max_right (|x|-1) (0:ℝ))
  by_cases hh : x ≤ 1-δ/2 ∧ -2*A ≤ u
  · rw [ite_eq_left hh]
    norm_num [lit]
    linarith [le_max_left u (0:ℝ)]
  rw [ite_eq_right hh]
  norm_num [lit]
  by_cases he : x ≤ 1-δ/2
  · have ht := lt_of_not_ge fun h => hh ⟨he,h⟩
    linarith [le_max_right u (0:ℝ)]
  · have hb := mul_le_mul_of_nonneg_left (le_of_not_ge he) hA.le
    linarith [le_max_left u (0:ℝ)]

/-- Combine the velocity and bad-reward exclusions in a single sum.
The event with both bounds has at least δk/8 successful pieces. -/
lemma tally (hp : p ≤ 1-δ) (hδ : 0 < δ) (hA : 0 < A) (he : A * δ = 8 * (C+1))
    {x q : ℕ → ℤ}
    (ht : -1 * k ≤ ∑ j ∈ Finset.range k, (gain v M r q j + -A * (disp r x j - p)))
    (ha : (∑ j ∈ Finset.range k, max (gain v M r q j) 0) ≤ C * k)
    (hb : (∑ j ∈ Finset.range k, max (|disp r x j| - 1) 0) ≤ δ / 8 * k) :
    δ/8 * k ≤ ∑ j ∈ Finset.range k, lit (ticket v M r δ A (x j - x (j+1)) (q j)) := by
  have h := ht.trans (Finset.sum_le_sum fun j _ => tally_piece hp hδ hA (disp r x j)
    (gain v M r q j))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at h
  have e (j : ℕ) :
      ticket v M r δ A (x j - x (j+1)) (q j) =
      if disp r x j ≤ 1 - δ/2 ∧ -2*A ≤ gain v M r q j then 1 else 0 := by
    unfold ticket disp gain
    rw [Int.cast_sub]
  simp only [e]
  apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
  have eq : A * δ * k = 8 * (C+1) * k := by rw [he]
  have hb' := mul_le_mul_of_nonneg_left hb hA.le
  linear_combination h + ha + hb' - eq / 8

end TetrominoDeposition.Sh.ChordEdge.Joining
