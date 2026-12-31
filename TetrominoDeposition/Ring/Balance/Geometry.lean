/-
Le Chen. Integer arc radii and the crossing costs of two exterior segments. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Balance.Target

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Ring.Balance

lemma arc_floor {L : ℕ} (hL : 32 ≤ L) {y : ℝ} (hy : 32*y ≤ L) :
    y ≤ ((L / 16 : ℕ) : ℝ) := by
  have h : L ≤ 32 * (L / 16) := by omega
  have h' : (L : ℝ) ≤ 32 * ((L / 16 : ℕ) : ℝ) := by exact_mod_cast h
  linarith only [hy, h']

/-- The second balance inequality pays once for each switch. The first
lets us bound each price using m*w. -/
lemma crossing {K K₀ M x A m w L : ℝ}
    (hK : 1 ≤ K) (hA : 0 < A) (hm : 0 < m) (hw : 0 < w)
    (hx : 1 ≤ x) (hx' : 24*(4*K + 4*K₀ + M) ≤ x)
    (hl : x ≤ m*w/A) (hu : x/2 ≤ L/(m*w^2)) :
    4*(K*A) + 4*(K₀*m*w) + M*m*w ≤ L/(12*w) := by
  have ha : A ≤ m*w := (one_le_div hA).mp (hx.trans hl)
  have hp : K*A ≤ K*(m*w) := mul_le_mul_of_nonneg_left ha (by linarith)
  have hq := (le_div_iff₀ (by positivity : 0 < m*w^2)).mp hu
  calc
    _ ≤ (4*K + 4*K₀ + M)*(m*w) := by linarith only [hp]
    _ ≤ (x/24)*(m*w) := mul_le_mul_of_nonneg_right (by linarith only [hx']) (by positivity)
    _ ≤ _ := (le_div_iff₀ (by positivity)).mpr (by linarith only [hq])

lemma radii {D U x m w y : ℝ} {L : ℕ} (hL : 32 ≤ L)
    (hm : 1 ≤ m) (hw : 0 < w)
    (hd : 2*D ≤ x) (hx : 64 ≤ x) (hx' : 64*U ≤ x)
    (hu : x/2 ≤ (L:ℝ)/(m*w^2)) (hy : y^2 ≤ m*w^2) :
    D*w^2 ≤ L ∧ w^2 ≤ ((L / 16 : ℕ) : ℝ) ∧
      U*y^2 ≤ ((L / 16 : ℕ) : ℝ) := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hb := (le_div_iff₀ (by positivity : 0 < m*w^2)).mp hu
  have hr : x/2 * w^2 ≤ L :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg w) hm)
      (by linarith only [hx] : 0 ≤ x/2)).trans hb
  refine ⟨?_, arc_floor hL ?_, arc_floor hL ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hd] : D ≤ x/2) (sq_nonneg w)).trans hr
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hx] : 32 ≤ x/2) (sq_nonneg w)).trans hr
  · rw [← mul_assoc]
    exact (mul_le_mul (by linarith only [hx'] : 32*U ≤ x/2) hy
      (sq_nonneg y) (by linarith only [hx])).trans hb

end TetrominoDeposition.Ring.Balance
