/-
Le Chen. L:word-projection. Centring and second moment at a fixed count. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjection.Ticket
public import TetrominoDeposition.FiniteRing.WordProjection.Squares

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Test

open MeasureTheory ProbabilityTheory Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
    {fast slow : List (Letter L)} {S P : Finset (ZMod L)}

lemma centered (W : WordPair fast slow S P) (n : ℕ) :
    avg L μ (n+fast.length) (totalSign fast slow P) = 0 := by
  unfold totalSign
  rw [avg_sum _ (sign fast slow P)]
  apply Finset.sum_eq_zero
  intro z _
  unfold sign
  rw [avg_diff,hit_mean μ W (.inl rfl),hit_mean μ W (.inr rfl),sub_self]

private lemma diagonal (W : WordPair fast slow S P) (n : ℕ) (z : ZMod L) :
    avg L μ (n+fast.length) (fun w => sign fast slow P z w ^ 2) ≤
      2 * ticket μ n fast := by
  have hu : avg L μ n (vacant (inRegion P z) (fun _ => 1)) ≤ 1 := by
    have h : avg L μ n (fun _ => 1) = 1 := by simp [avg]
    refine le_trans (avg_le n ?_) h.le
    intro w _
    simp only [vacant]
    split <;> norm_num
  have h := mul_le_of_le_one_right (ticket_nonneg μ n fast) hu
  have e : avg L μ (n+fast.length) (fun w => hit fast P z w + hit slow P z w) =
      avg L μ (n+fast.length) (hit fast P z) + avg L μ (n+fast.length) (hit slow P z) :=
    integral_add Integrable.of_finite Integrable.of_finite
  refine le_trans (avg_le (G := fun w => hit fast P z w + hit slow P z w) _ ?_) ?_
  · intro w _
    unfold sign hit
    split <;> split <;> norm_num
  · rw [e,hit_mean μ W (.inl rfl),hit_mean μ W (.inr rfl),two_mul]
    exact add_le_add h h

private lemma disjoint (W : WordPair fast slow S P) (n : ℕ) (z y : ZMod L)
    (hd : ¬ ∃ x : ZMod L, x-z ∈ P ∧ x-y ∈ P) :
    avg L μ (n+fast.length)
      (fun b => sign fast slow P z b * sign fast slow P y b) = 0 := by
  let G := sign fast slow P z
  have eg (b : List (Letter L)) :
      G b = G (b.filter (fun a => !(inRegion P y a))) := by
    have eq : (b.filter (fun a => !(inRegion P y a))).filter (inRegion P z) =
        b.filter (inRegion P z) := by
      rw [List.filter_filter]
      congr 1
      funext a
      by_cases hx : a.1-z ∈ P
      · have he : a.1-y ∉ P := fun he => hd ⟨_,hx,he⟩
        simp [inRegion,hx,he]
      · simp [inRegion,hx]
    simp only [G,sign,hit,eq]
  change avg L μ (n+fast.length) (fun b => G b * (hit fast P y b - hit slow P y b)) = 0
  simp_rw [mul_sub]
  rw [avg_diff,test_hit W (.inl rfl) n y G G (fun b _ _ => eg b),
    test_hit W (.inr rfl) n y G G (fun b _ _ => eg b),sub_self]

lemma budget (W : WordPair fast slow S P) (n : ℕ) :
    avg L μ (n+fast.length) (fun w => totalSign fast slow P w ^ 2) ≤
      78 * ticket μ n fast * L :=
  squares W (ticket_nonneg μ n fast) (sign fast slow P) (diagonal W n) (disjoint W n)

end TetrominoDeposition.FiniteRing.Test
