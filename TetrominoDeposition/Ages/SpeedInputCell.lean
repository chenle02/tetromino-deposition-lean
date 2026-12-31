/-
Le Chen. The choice of a cell of slopes by consecutive secants. Book, Chapter 14, with a
finite maximum in place of the walk.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.SpeedInputProof

/-- The symmetric second difference, not divided by the step. -/
def bend (g : ℝ → ℝ) (r x : ℝ) : ℝ := g (x+r) + g (x-r) - 2 * g x

/-- From a centre with second difference at least m₀ r one finds a nearby
centre whose seven slopes meet the secant conditions with K = 27. -/
lemma exists_cell {g : ℝ → ℝ} {r m₀ x₀ : ℝ} (hr : 0 < r) (hm : 0 < m₀)
    (h0 : ∀ x, 0 ≤ bend g r x) (h2 : ∀ x, bend g r x ≤ 2 * r) (hx : m₀ * r ≤ bend g r x₀) :
    ∃ b m : ℝ, m₀ ≤ m ∧ |b - x₀| ≤ r * Real.sqrt (2 / m₀) ∧
      m * r ≤ (g (b+2*r) - g (b+r)) - (g (b-r) - g (b-2*r)) ∧
      (g (b+3*r) - g (b+2*r)) - (g (b-2*r) - g (b-3*r)) ≤ 27 * m * r := by
  let D : ℤ → ℝ := fun j => bend g r (x₀ + j * r)
  let w : ℤ → ℝ := fun j => (1 + |(j:ℝ)|) ^ 2
  have hw : ∀ j, 0 < w j := fun j => by positivity
  have hD0 : m₀ * r ≤ D 0 := by simpa [D] using hx
  have hw0 : w 0 = 1 := by simp [w]
  have hs0 : 0 ≤ Real.sqrt (2 / m₀) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (2 / m₀) ^ 2 = 2 / m₀ := Real.sq_sqrt (by positivity)
  -- a large index cannot beat the initial centre
  have hfar : ∀ j : ℤ, Real.sqrt (2 / m₀) < |(j:ℝ)| → D j / w j ≤ D 0 / w 0 := fun j hj => by
    rw [hw0, div_one, div_le_iff₀ (hw j)]
    have h1 : 2 / m₀ ≤ w j := by
      rw [← hsq]; exact pow_le_pow_left₀ hs0 (by linarith) 2
    have h3 : 2 ≤ m₀ * w j := by rwa [div_le_iff₀' hm] at h1
    calc D j ≤ 2 * r := h2 _
      _ ≤ m₀ * w j * r := by gcongr
      _ = m₀ * r * w j := by ring
      _ ≤ D 0 * w j := by gcongr
  let n : ℤ := ⌈Real.sqrt (2 / m₀)⌉
  have hn : 0 ≤ n := Int.ceil_nonneg hs0
  obtain ⟨j, -, hj⟩ := (Finset.Icc (-n) n).exists_max_image (fun j => D j / w j)
    ⟨0, Finset.mem_Icc.2 ⟨by omega, hn⟩⟩
  have hmax : ∀ i, D i / w i ≤ D j / w j := fun i => by
    by_cases hi : i ∈ Finset.Icc (-n) n
    · exact hj i hi
    · refine (hfar i ?_).trans (hj 0 (Finset.mem_Icc.2 ⟨by omega, hn⟩))
      have h1 : n < |i| := by
        by_contra h
        exact hi (Finset.mem_Icc.2 (abs_le.1 (not_lt.1 h)))
      have h3 : (n:ℝ) < |(i:ℝ)| := by exact_mod_cast h1
      exact (Int.le_ceil _).trans_lt h3
  have hjw : m₀ * r * w j ≤ D j := by
    have := hmax 0
    rw [hw0, div_one, le_div_iff₀ (hw j)] at this
    exact (mul_le_mul_of_nonneg_right hD0 (hw j).le).trans this
  have hw1 : 1 ≤ w j := by
    have := abs_nonneg (j:ℝ)
    exact one_le_pow₀ (by linarith)
  have hnear : ∀ k : ℤ, D (j+k) ≤ (1 + |(k:ℝ)|)^2 * D j := fun k => by
    have h1 := hmax (j+k)
    rw [div_le_div_iff₀ (hw _) (hw _)] at h1
    have h3 : w (j+k) ≤ w j * (1 + |(k:ℝ)|)^2 := by
      simp only [w, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have := abs_add_le (j:ℝ) (k:ℝ)
      push_cast
      nlinarith [abs_nonneg (j:ℝ), abs_nonneg (k:ℝ), mul_nonneg (abs_nonneg (j:ℝ)) (abs_nonneg (k:ℝ))]
    have h4 : D (j+k) * w j ≤ ((1 + |(k:ℝ)|)^2 * D j) * w j :=
      h1.trans ((mul_le_mul_of_nonneg_left h3 (h0 _)).trans_eq (by ring))
    exact le_of_mul_le_mul_right h4 (hw j)
  have hr' := hr.ne'
  refine ⟨x₀ + j*r, D j / r, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hr]
    exact (le_mul_of_one_le_right (by positivity) hw1).trans hjw
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos hr, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hr.le
    rw [le_div_iff₀ hm]
    have h1 : m₀ * w j * r ≤ 2 * r := by
      calc m₀ * w j * r = m₀ * r * w j := by ring
        _ ≤ D j := hjw
        _ ≤ 2 * r := h2 _
    have h3 := le_of_mul_le_mul_right h1 hr
    have h4 : |(j:ℝ)|^2 ≤ w j := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    nlinarith
  · rw [div_mul_cancel₀ _ hr']
    have a1 := h0 (x₀ + j*r + r)
    have a2 := h0 (x₀ + j*r - r)
    simp only [D, bend] at a1 a2 ⊢
    rw [show x₀ + j*r + r + r = x₀ + j*r + 2*r by ring, add_sub_cancel_right] at a1
    rw [show x₀ + j*r - r - r = x₀ + j*r - 2*r by ring, sub_add_cancel] at a2
    linarith
  · rw [mul_assoc, div_mul_cancel₀ _ hr']
    have a1 := hnear 1
    have a2 := hnear 2
    have b1 := hnear (-1)
    have b2 := hnear (-2)
    norm_num [D, bend] at a1 a2 b1 b2 ⊢
    ring_nf at a1 a2 b1 b2 ⊢
    linarith

end TetrominoDeposition.Ages.SpeedInputProof
