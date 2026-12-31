/-
Le Chen. Integer steps between any two representatives in the doubled period. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Passages

/-- Round every affine interpolation point down. Consecutive rounding
errors differ by at most one, and the two integer endpoints stay fixed. -/
lemma route_steps {L k : ℕ} {x y : ℤ} {W : ℝ} (hk : 0 < k)
    (hW : 2*(L:ℝ)/(k:ℝ) + 1 ≤ 2*W)
    (hx : |(x:ℝ)-L| ≤ L) (hy : |(y:ℝ)-L| ≤ L) :
    ∃ f : ℕ → ℤ, f 0 = y ∧ f k = x ∧ (∀ i ≤ k, |(f i:ℝ)-L| ≤ L) ∧
      ∀ i < k, |(f i:ℝ) - f (i+1)| ≤ 2*W := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨hxl,hxr⟩ := abs_le.mp hx
  obtain ⟨hyl,hyr⟩ := abs_le.mp hy
  have x₀ : 0 ≤ (x:ℝ) := by linarith only [hxl]
  have y₀ : 0 ≤ (y:ℝ) := by linarith only [hyl]
  have x₁ : (x:ℝ) ≤ 2*(L:ℝ) := by linarith only [hxr]
  have y₁ : (y:ℝ) ≤ 2*(L:ℝ) := by linarith only [hyr]
  let a (i : ℕ) := (1 - (i:ℝ)/k) * y + ((i:ℝ)/k) * x
  refine ⟨fun i => ⌊a i⌋,?_,?_,?_,?_⟩
  · simp [a]
  · simp [a,div_self hk'.ne']
  · intro i hi
    change |(⌊a i⌋:ℝ) - L| ≤ L
    have hi₀ : 0 ≤ (i:ℝ)/k := div_nonneg (Nat.cast_nonneg _) hk'.le
    have hi₁ : 0 ≤ 1 - (i:ℝ)/k :=
      sub_nonneg.mpr ((div_le_one hk').mpr (Nat.cast_le.mpr hi))
    have ha : 0 ≤ a i := add_nonneg (mul_nonneg hi₁ y₀) (mul_nonneg hi₀ x₀)
    have hb : a i ≤ 2*(L:ℝ) := by
      refine (add_le_add (mul_le_mul_of_nonneg_left y₁ hi₁)
        (mul_le_mul_of_nonneg_left x₁ hi₀)).trans_eq ?_
      ring
    have hl : 0 ≤ (⌊a i⌋:ℝ) := Int.cast_nonneg (Int.floor_nonneg.mpr ha)
    have hu := (Int.floor_le (a i)).trans hb
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
  · intro i _
    change |(⌊a i⌋:ℝ) - ⌊a (i+1)⌋| ≤ 2*W
    have he : a (i+1) - a i = ((x:ℝ)-y)/k := by
      unfold a
      simp only [Nat.cast_add,Nat.cast_one]
      ring
    have hd : |a (i+1) - a i| ≤ 2*(L:ℝ)/k := by
      rw [he,abs_div,abs_of_pos hk']
      exact div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith only [x₀,y₁],by linarith only [x₁,y₀]⟩) hk'.le
    apply abs_le.mpr
    constructor
    · linarith only [hW,(abs_le.mp hd).2,Int.floor_le (a (i+1)),Int.lt_floor_add_one (a i)]
    · linarith only [hW,(abs_le.mp hd).1,Int.floor_le (a i),Int.lt_floor_add_one (a (i+1))]

end TetrominoDeposition.Ring.Passages
