/-
Le Chen. T4 of the short route, sixth part: exits from the boundary, without probability. A
left boundary makes the horizontal increments smaller; a bottom-first path is a bottom sum and
a growth from its exit; a growth is unchanged when the rectangle is rotated by a half turn.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Growth
public import TetrominoDeposition.Goe.GeoTail.FirstSide
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

/-- The cells of a configuration. -/
def cellsOf (x : Slot m n → ℕ) (p q : ℕ) : ℕ := x (cell p q)

lemma height_step (x : Slot m n → ℕ) (p q : ℕ) : height x (p + 1) (q + 1) =
    max (height x p (q + 1)) (height x (p + 1) q) + cellsOf x p q := by rw [height]; rfl

lemma grow_step (c : ℕ → ℕ → ℕ) (p q : ℕ) :
    grow c (p + 1) (q + 1) = max (grow c p (q + 1)) (grow c (p + 1) q) + c p q := by rw [grow]

/-! ### The comparison of increments -/

lemma noBot_bottom (x : Slot m n → ℕ) (p : ℕ) : height (noBot x) p 0 = 0 := by
  induction p with
  | zero => rw [height]
  | succ p ip => rw [height, ip]; rfl

lemma noLeft_left (x : Slot m n → ℕ) (q : ℕ) : height (noLeft x) 0 q = 0 := by
  induction q with
  | zero => rw [height]
  | succ q iq => rw [height, iq]; rfl

/-- One step: from the two incoming increments to the two outgoing ones. -/
lemma increments (x : Slot m n → ℕ) (p q : ℕ) :
    height (noBot x) (p + 1) q + grow (cellsOf x) p q ≤
        height (noBot x) p q + grow (cellsOf x) (p + 1) q ∧
      grow (cellsOf x) p (q + 1) + height (noBot x) p q ≤
        grow (cellsOf x) p q + height (noBot x) p (q + 1) := by
  induction p generalizing q with
  | zero =>
    have v (q : ℕ) : grow (cellsOf x) 0 (q + 1) + height (noBot x) 0 q ≤
        grow (cellsOf x) 0 q + height (noBot x) 0 (q + 1) := by
      rw [grow_left, grow_left, height]; omega
    refine ⟨?_, v q⟩
    induction q with
    | zero => rw [noBot_bottom, noBot_bottom, grow_zero, grow_zero]
    | succ q iq =>
      have a := v q
      have e1 := height_step (noBot x) 0 q
      have e2 := grow_step (cellsOf x) 0 q
      have e3 : cellsOf (noBot x) 0 q = cellsOf x 0 q := rfl
      omega
  | succ p ip =>
    have v (q : ℕ) : grow (cellsOf x) (p + 1) (q + 1) + height (noBot x) (p + 1) q ≤
        grow (cellsOf x) (p + 1) q + height (noBot x) (p + 1) (q + 1) := by
      have a := (ip q).1
      have b := (ip q).2
      have e1 := height_step (noBot x) p q
      have e2 := grow_step (cellsOf x) p q
      have e3 : cellsOf (noBot x) p q = cellsOf x p q := rfl
      omega
    refine ⟨?_, v q⟩
    induction q with
    | zero => rw [noBot_bottom, noBot_bottom, grow_zero, grow_zero]
    | succ q iq =>
      have a := v q
      have e1 := height_step (noBot x) (p + 1) q
      have e2 := grow_step (cellsOf x) (p + 1) q
      have e3 : cellsOf (noBot x) (p + 1) q = cellsOf x (p + 1) q := rfl
      omega

/-- **The comparison.** When the best path to (p + k, q) may start along the left side, the growth
gains at least as much over the last k columns as the height does. -/
theorem gain_le (x : Slot m n → ℕ) (p k q : ℕ)
    (h : height (noLeft x) (p + k) q ≤ height (noBot x) (p + k) q) :
    height x (p + k) q + grow (cellsOf x) p q ≤ height x p q + grow (cellsOf x) (p + k) q := by
  have s (k : ℕ) : height (noBot x) (p + k) q + grow (cellsOf x) p q ≤
      height (noBot x) p q + grow (cellsOf x) (p + k) q := by
    induction k with
    | zero => rfl
    | succ k ih => have := (increments x (p + k) q).1; rw [← add_assoc]; omega
  have a := s k
  rw [height_max x (p + k) q, max_eq_right h, height_max x p q]
  omega

/-! ### Exits along the bottom -/

/-- The cells seen from the column k. -/
def shift (k : ℕ) (c : ℕ → ℕ → ℕ) (p q : ℕ) : ℕ := c (p + k) q

/-- **The exit.** A bottom-first height is at most the sum of the bottom up to some exit k and the
growth from the column k. The other half is `exit_le` in `Long.lean`. -/
theorem exit_exists (x : Slot m n → ℕ) (p q : ℕ) :
    ∃ k ≤ p, height (noLeft x) (p + 1) (q + 1) ≤
      ∑ i ∈ Finset.range (k + 1), x (bot i) + grow (shift k (cellsOf x)) (p + 1 - k) (q + 1) := by
  have bottom (p : ℕ) : height (noLeft x) p 0 = ∑ i ∈ Finset.range p, x (bot i) := by
    induction p with
    | zero => rw [height]; rfl
    | succ p ip => rw [height, ip, Finset.sum_range_succ]; rfl
  induction p generalizing q with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    induction q with
    | zero =>
      rw [height, noLeft_left, bottom, grow, grow_left, grow_zero]
      change max 0 _ + cellsOf x 0 0 ≤ _ + (max 0 0 + cellsOf x (0 + 0) 0)
      simp
    | succ q iq =>
      rw [height, noLeft_left, grow, grow_left]
      change max 0 _ + cellsOf x 0 (q + 1) ≤ _ + (max 0 _ + cellsOf x (0 + 0) (q + 1))
      simp only [Nat.zero_max, add_zero, Nat.sub_zero, zero_add] at iq ⊢
      omega
  | succ p ip =>
    -- one more cell on the right of the row q, from an exit k ≤ p
    have right (q : ℕ) (k : ℕ) (hk : k ≤ p) : grow (shift k (cellsOf x)) (p + 1 - k) (q + 1) +
        cellsOf x (p + 1) q ≤ grow (shift k (cellsOf x)) (p + 1 + 1 - k) (q + 1) := by
      rw [show p + 1 + 1 - k = (p + 1 - k) + 1 by omega, grow]
      have : shift k (cellsOf x) (p + 1 - k) q = cellsOf x (p + 1) q := by
        rw [shift, Nat.sub_add_cancel (by omega)]
      omega
    have up (q : ℕ) (k : ℕ) (hk : k ≤ p + 1) :
        grow (shift k (cellsOf x)) (p + 1 + 1 - k) q + cellsOf x (p + 1) q ≤
          grow (shift k (cellsOf x)) (p + 1 + 1 - k) (q + 1) := by
      rw [show p + 1 + 1 - k = (p + 1 - k) + 1 by omega, grow]
      have : shift k (cellsOf x) (p + 1 - k) q = cellsOf x (p + 1) q := by
        rw [shift, Nat.sub_add_cancel (by omega)]
      omega
    induction q with
    | zero =>
      obtain ⟨k, hk, h⟩ := ip 0
      have e := height_step (noLeft x) (p + 1) 0
      have e' : cellsOf (noLeft x) (p + 1) 0 = cellsOf x (p + 1) 0 := rfl
      rcases le_total (height (noLeft x) (p + 1 + 1) 0) (height (noLeft x) (p + 1) (0 + 1))
        with c | c
      · refine ⟨k, by omega, ?_⟩
        have := right 0 k hk
        omega
      · refine ⟨p + 1, le_rfl, ?_⟩
        have := up 0 (p + 1) le_rfl
        have := bottom (p + 1 + 1)
        omega
    | succ q iq =>
      obtain ⟨k, hk, h⟩ := ip (q + 1)
      obtain ⟨j, hj, g⟩ := iq
      have e := height_step (noLeft x) (p + 1) (q + 1)
      have e' : cellsOf (noLeft x) (p + 1) (q + 1) = cellsOf x (p + 1) (q + 1) := rfl
      rcases le_total (height (noLeft x) (p + 1 + 1) (q + 1))
        (height (noLeft x) (p + 1) (q + 1 + 1)) with c | c
      · refine ⟨k, by omega, ?_⟩
        have := right (q + 1) k hk
        omega
      · refine ⟨j, hj, ?_⟩
        have := up (q + 1) j hj
        omega

/-! ### The half turn -/

/-- The first step in the place of the last one. -/
lemma grow_first (c : ℕ → ℕ → ℕ) (p q : ℕ) :
    grow c (p + 1) (q + 1) = c 0 0 + max (grow (fun a b => c (a + 1) b) p (q + 1))
      (grow (fun a b => c a (b + 1)) (p + 1) q) := by
  have a := grow_step c p q
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => simp only [grow_left, grow_zero] at a ⊢; omega
    | succ q iq =>
      have i := iq (grow_step c 0 q)
      have b := grow_step (fun a b => c a (b + 1)) 0 q
      simp only [grow_left] at a b i ⊢
      omega
  | succ p ip =>
    induction q with
    | zero =>
      have i := ip 0 (grow_step c p 0)
      have b := grow_step (fun a b => c (a + 1) b) p 0
      simp only [grow_zero] at a b i ⊢
      omega
    | succ q iq =>
      have i := ip (q + 1) (grow_step c p (q + 1))
      have j := iq (grow_step c (p + 1) q)
      have b := grow_step (fun a b => c (a + 1) b) p (q + 1)
      have d := grow_step (fun a b => c a (b + 1)) (p + 1) q
      beta_reduce at b d
      omega

/-- The cells of the rectangle p × q after a half turn. -/
def rev (p q : ℕ) (c : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ := c (p - 1 - a) (q - 1 - b)

/-- **The half turn** does not change the growth of the full rectangle. -/
theorem grow_rev (c : ℕ → ℕ → ℕ) (p q : ℕ) : grow (rev p q c) p q = grow c p q := by
  induction p generalizing q c with
  | zero => rw [grow_left, grow_left]
  | succ p ip =>
    induction q generalizing c with
    | zero => rw [grow_zero, grow_zero]
    | succ q iq =>
      have a : grow (rev (p + 1) (q + 1) c) p (q + 1) =
          grow (fun a b => c (a + 1) b) p (q + 1) := by
        rw [← ip]
        rcases p with _ | p
        · rw [grow_left, grow_left]
        refine grow_congr (m := p) (n := q) (fun a b ha hb => ?_) _ _ le_rfl le_rfl
        simp only [rev]
        congr 1 <;> omega
      have b : grow (rev (p + 1) (q + 1) c) (p + 1) q =
          grow (fun a b => c a (b + 1)) (p + 1) q := by
        rw [← iq]
        rcases q with _ | q
        · rw [grow_zero, grow_zero]
        refine grow_congr (m := p) (n := q) (fun a b ha hb => ?_) _ _ le_rfl le_rfl
        simp only [rev]
        congr 1 <;> omega
      rw [grow_step, a, b, grow_first c]
      have : rev (p + 1) (q + 1) c p q = c 0 0 := by simp [rev]
      omega

/-- The growth from the column k is a growth of the turned rectangle, stopped k columns earlier. -/
theorem shift_rev (c : ℕ → ℕ → ℕ) (p q k : ℕ) (hk : k ≤ p) :
    grow (shift k c) (p + 1 - k) (q + 1) = grow (rev (p + 1) (q + 1) c) (p + 1 - k) (q + 1) := by
  rw [← grow_rev (shift k c)]
  refine grow_congr (m := p - k) (n := q) (fun a b ha hb => ?_) _ _ (by omega) le_rfl
  simp only [rev, shift]
  congr 1; omega

end TetrominoDeposition.Goe.GeoTail
