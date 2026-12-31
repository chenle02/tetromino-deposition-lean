/-
Le Chen. The mean cost of equal pieces and a final shorter piece. Book, Chapter 14.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {f : ℝ → ℝ} {K D t B s L r : ℝ}

/-- If the total interval is at least D times the piece, the remaining
piece costs at most 2K/D in normalized units. -/
lemma ratio_plateau_pack (hK : 0 < K) (hD : 0 < D) (ht : 0 < t) (hB : 0 < B)
    (hn : ∀ x, 0 ≤ x → 0 ≤ f x) (hb : ∀ x, 0 ≤ x → f x ≤ K*(1+x/t)*B)
    (hs : t ≤ s) (hL : D*s ≤ L) {n : ℕ} (hr : 0 ≤ r) (hr' : r ≤ s)
    (he : L = n*s+r) :
    n*f s + f r ≤ (f s/(s/t*B) + 2*K/D)*(L/t*B) := by
  have hs₀ := ht.trans_le hs
  have h₁ : (n:ℝ) ≤ L/s := (le_div_iff₀ hs₀).mpr (by rw [he]; exact le_add_of_nonneg_right hr)
  have h₂ : 1 + r/t ≤ 2*(s/t) := by
    rw [two_mul]
    exact add_le_add ((one_le_div ht).mpr hs) (div_le_div_of_nonneg_right hr' ht.le)
  rw [add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_right h₁ (hn s hs₀.le)).trans_eq ?_) ?_
  · field_simp
  refine (hb r hr).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ hK.le) hB.le).trans ?_)
  have h₃ : s ≤ L/D := (le_div_iff₀' hD).mpr hL
  calc
    _ = (2*K/t*B)*s := by ring
    _ ≤ (2*K/t*B)*(L/D) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by ring

lemma ratio_plateau_subadd (ha : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y) ≤ f x + f y)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (n : ℕ) :
    f (n*s+r) ≤ n*f s + f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ha s (n*s+r) hs (by positivity)
    rw [Nat.cast_succ,show ((n:ℝ)+1)*s+r = s+(n*s+r) by ring]
    linarith only [h,ih]

lemma ratio_plateau_compare (hK : 0 < K) (hD : 0 < D) (ht : 0 < t) (hB : 0 < B)
    (hn : ∀ x, 0 ≤ x → 0 ≤ f x)
    (ha : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y) ≤ f x + f y)
    (hb : ∀ x, 0 ≤ x → f x ≤ K*(1+x/t)*B) (hs : t ≤ s) (hL : D*s ≤ L) :
    f L/(L/t*B) ≤ f s/(s/t*B) + 2*K/D := by
  have hs₀ := ht.trans_le hs
  have hL₀ := (mul_pos hD hs₀).trans_le hL
  let n := ⌊L/s⌋₊
  let r := L-n*s
  have hr : 0 ≤ r :=
    sub_nonneg.mpr ((le_div_iff₀ hs₀).mp (Nat.floor_le (div_pos hL₀ hs₀).le))
  have hr' : r ≤ s := by
    have h : L < ((n:ℝ)+1)*s := (div_lt_iff₀ hs₀).mp (Nat.lt_floor_add_one _)
    unfold r
    linarith only [h]
  have he : L = n*s+r := (add_sub_cancel _ _).symm
  rw [div_le_iff₀ (by positivity : 0 < L/t*B)]
  refine le_trans ?_ (ratio_plateau_pack hK hD ht hB hn hb hs hL hr hr' he)
  rw [he]
  exact ratio_plateau_subadd ha hs₀.le hr n

end TetrominoDeposition.Ages.Diagram
