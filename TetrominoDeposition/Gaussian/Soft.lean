/-
Le Chen. The smooth maximum as a function of its last offer. Book, Chapter 16. The comparison
follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.BlockTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Gaussian

def soft (τ A x : ℝ) := τ * Real.log (A + Real.exp (x/τ))

def share (τ A x : ℝ) := Real.exp (x/τ) / (A + Real.exp (x/τ))

def bend (τ A x : ℝ) := share τ A x * (1 - share τ A x) / τ

variable {τ A : ℝ}

lemma share_bounds (_ht : 0 < τ) (ha : 0 < A) (x : ℝ) :
    0 ≤ share τ A x ∧ share τ A x ≤ 1 := by
  have he := Real.exp_pos (x/τ)
  unfold share
  exact ⟨div_nonneg he.le (add_pos ha he).le, (div_le_one (add_pos ha he)).mpr
    (le_add_of_nonneg_left ha.le)⟩

lemma bend_bounds (ht : 0 < τ) (ha : 0 < A) (x : ℝ) :
    |bend τ A x| ≤ 1/τ := by
  obtain ⟨hp,hq⟩ := share_bounds ht ha x
  have hn := sub_nonneg.mpr hq
  unfold bend
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hp hn) ht.le)]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right hp (sub_le_self 1 hp)).trans hq) ht.le

end TetrominoDeposition.Gaussian
