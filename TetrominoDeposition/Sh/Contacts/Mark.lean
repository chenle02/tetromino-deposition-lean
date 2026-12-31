/-
Le Chen. T:sh-order. The mark on a successful replacement. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorContactsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Contacts

variable {M M' b ℓ : ℝ}

/-- Whole allowance for the new maximum M' at the original observation. -/
def markAllowance (M M' b ℓ : ℝ) : ℤ := ⌈M' - M - 0.999 * b * ℓ⌉

/-- The rounding loss is strictly below one. At bℓ = 1000 this still leaves
the threshold above M + 0.998bℓ used by the double exclusion. -/
lemma markAllowance_bounds (hsize : 1000 ≤ b * ℓ)
    (hlo : M + 0.999 * b * ℓ ≤ M') (hhi : M' ≤ M + 3.001 * b * ℓ) :
    let i := markAllowance M M' b ℓ
    0 ≤ i ∧ i ≤ ⌈2.002 * b * ℓ⌉ ∧ (i : ℝ) ≤ 4 * b * ℓ ∧
      M + 0.998 * b * ℓ < M' - i ∧ M' - i ≤ M + 0.999 * b * ℓ := by
  dsimp only [markAllowance]
  have hround := Int.ceil_lt_add_one (M' - M - 0.999 * b * ℓ)
  refine ⟨Int.ceil_nonneg (by linarith only [hlo]), Int.ceil_mono (by linarith only [hhi]),
    ?_, ?_, ?_⟩
  · linarith only [hround, hhi, hsize]
  · linarith only [hround, hsize]
  · linarith only [Int.le_ceil (M' - M - 0.999 * b * ℓ)]

/-- Q d consists of physical cuts at which both best labels can reach score d.
Ages after the slab correspond to cuts strictly below e. For the chosen i,
the cut s qualifies and every qualifying age is at most R beyond its age.
This is the pointwise criterion for retaining s, even if the supremum of
the qualifying ages is not attained. -/
theorem retained_after_slab {Q : ℝ → Set ℝ} (hQ : Antitone Q) {s e R : ℝ}
    (hsize : 1000 ≤ b * ℓ)
    (hlo : M + 0.999 * b * ℓ ≤ M') (hhi : M' ≤ M + 3.001 * b * ℓ)
    (hs : s ∈ Q (M + 0.999 * b * ℓ))
    (hno : ∀ u < e, u ∉ Q (M + 0.998 * b * ℓ)) (he : s - R ≤ e) :
    ∃ i : ℤ, 0 ≤ i ∧ (i : ℝ) ≤ 4 * b * ℓ ∧ s ∈ Q (M' - i) ∧
      ∀ u ∈ Q (M' - i), s - R ≤ u := by
  obtain ⟨hi, -, hi', hlow, hupp⟩ := markAllowance_bounds hsize hlo hhi
  refine ⟨markAllowance M M' b ℓ, hi, hi', hQ hupp hs, fun u hu => he.trans ?_⟩
  exact le_of_not_gt fun h => hno u h (hQ hlow.le hu)

end TetrominoDeposition.Sh.Contacts
