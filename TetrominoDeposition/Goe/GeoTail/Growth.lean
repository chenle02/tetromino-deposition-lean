/-
Le Chen. T4 of the short route, second part: the passage of the geometric model is the height
of a corner growth with zero boundary, and is at most the height of the stationary model.
-/
module

public import TetrominoDeposition.Goe.GeoModelTarget
public import TetrominoDeposition.Goe.GeoTail.Quadrant
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe.GeoTail

open Geo

/-- The growth with zero boundary from the cells c. -/
def grow (c : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | p + 1, q + 1 => max (grow c p (q + 1)) (grow c (p + 1) q) + c p q

lemma grow_left (c : ℕ → ℕ → ℕ) (q : ℕ) : grow c 0 q = 0 := by rw [grow]

lemma grow_zero (c : ℕ → ℕ → ℕ) (p : ℕ) : grow c p 0 = 0 := by cases p <;> rw [grow]

/-- The weights seen from the start (i, l): p steps change the label and q steps keep it. -/
def seen (w : Weights) (i l : ℤ) (p q : ℕ) : ℕ := w (i + p, l + (p + q : ℕ))

/-- **The passage with its start weight is a growth**, exactly. -/
theorem passage_grow (w : Weights) (i l : ℤ) (L p q : ℕ) (h : p + q = L) :
    passage w i l L (i + p) + w (i, l) = grow (seen w i l) (p + 1) (q + 1) := by
  induction L generalizing p q with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    simp [passage, grow, seen]
  | succ L ih =>
    have last : w (i + p, l + L + 1) = seen w i l p q := by
      rw [seen, h]; push_cast; rw [add_assoc]
    rw [passage, last, grow]
    rcases p with _ | p
    · obtain rfl : q = L + 1 := by omega
      have := ih 0 L (by omega)
      simp only [Nat.cast_zero, add_zero, ite_true] at this ⊢
      rw [grow_left, Nat.zero_max]
      omega
    · have ne : i + ((p + 1 : ℕ) : ℤ) ≠ i := by push_cast; omega
      have e : i + ((p + 1 : ℕ) : ℤ) - 1 = i + p := by push_cast; ring
      rw [ite_eq_right ne]
      have b := ih p q (by omega)
      rcases q with _ | q
      · have eq : i + ((p + 1 : ℕ) : ℤ) = i + L + 1 := by push_cast; omega
        rw [ite_eq_left eq, e, grow_zero, Nat.max_zero]
        omega
      · have nq : i + ((p + 1 : ℕ) : ℤ) ≠ i + L + 1 := by push_cast; omega
        have a := ih (p + 1) q (by omega)
        rw [ite_eq_right nq, e]
        omega

variable {m n : ℕ}

/-- The growth is at most the stationary height on the same cells. -/
theorem grow_le_height (x : Slot m n → ℕ) (c : ℕ → ℕ → ℕ)
    (hc : ∀ p q, p ≤ m → q ≤ n → c p q = x (cell p q)) (p q : ℕ) (hp : p ≤ m + 1)
    (hq : q ≤ n + 1) : grow c p q ≤ height x p q := by
  induction p generalizing q with
  | zero => rw [grow_left]; exact Nat.zero_le _
  | succ p ip =>
    induction q with
    | zero => rw [grow_zero]; exact Nat.zero_le _
    | succ q iq =>
      rw [grow, height, hc p q (by omega) (by omega)]
      have := ip (q + 1) (by omega) hq
      have := iq (by omega)
      omega

/-- The growth reads only the cells of its rectangle. -/
lemma grow_congr {c d : ℕ → ℕ → ℕ} (h : ∀ p q, p ≤ m → q ≤ n → c p q = d p q) (p q : ℕ)
    (hp : p ≤ m + 1) (hq : q ≤ n + 1) : grow c p q = grow d p q := by
  induction p generalizing q with
  | zero => rw [grow_left, grow_left]
  | succ p ip =>
    induction q with
    | zero => rw [grow_zero, grow_zero]
    | succ q iq =>
      rw [grow, grow, h p q (by omega) (by omega), ip (q + 1) (by omega) hq, iq (by omega)]

end TetrominoDeposition.Goe.GeoTail
