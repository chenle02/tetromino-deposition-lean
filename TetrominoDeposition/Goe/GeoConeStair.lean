/-
Le Chen. ConeModulus, first part: the joint law of the stationary height along a staircase.
The corner moves over the cells below the staircase preserve the product law, and the
increments of the height along the staircase are coordinates of the moved configuration.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Quadrant
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

/-- The first h k cells of each column k, for k below i. -/
def stairs (h : ℕ → ℕ) : ℕ → (Slot m n → ℕ) → Slot m n → ℕ
  | 0, x => x
  | i + 1, x => column i (h i) (stairs h i x)

/-- The moves over the staircase preserve the product law. -/
theorem stairs_preserving (μ : Slot m n → Measure ℕ) [∀ l, SigmaFinite (μ l)]
    (c r : Slot m n → ℝ) (c0 : ∀ l, 0 ≤ c l) (r0 : ∀ l, 0 ≤ r l)
    (hμ : ∀ l k, μ l {k} = ENNReal.ofReal (c l * r l ^ k))
    (hr : ∀ i j, r (bot i) * r (left j) = r (cell i j)) (h : ℕ → ℕ) (i : ℕ) :
    MeasurePreserving (stairs h i) (Measure.pi μ) (Measure.pi μ) := by
  have col (i j : ℕ) : MeasurePreserving (column (m := m) (n := n) i j)
      (Measure.pi μ) (Measure.pi μ) := by
    induction j with
    | zero => exact MeasurePreserving.id _
    | succ j ih =>
      exact (turn_preserving (by simp [bot, left]) (by simp [bot, cell]) (by simp [left, cell])
        μ c r c0 r0 hμ (hr i j)).comp ih
  induction i with
  | zero => exact MeasurePreserving.id _
  | succ i ih => exact (col i (h i)).comp ih

/-- The coordinates that a column does not touch. -/
lemma column_other (i j : ℕ) (y : Slot m n → ℕ) (l : Slot m n) (hb : l ≠ bot i)
    (hl : ∀ j' < j, l ≠ left j') (hc : ∀ j' < j, l ≠ cell i j') : column i j y l = y l := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [column, turn_other _ hb (hl j j.lt_succ_self) (hc j j.lt_succ_self)]
    exact ih (fun j' h => hl j' (h.trans j.lt_succ_self)) fun j' h => hc j' (h.trans j.lt_succ_self)

/-- One column: the state after j cells reads the increments of the height. -/
lemma column_reads (x y : Slot m n → ℕ) (i J : ℕ) (hJ : J ≤ n + 1)
    (ha : ∀ j < J, height x i (j + 1) = height x i j + y (left j))
    (hb : height x (i + 1) 0 = height x i 0 + y (bot i))
    (hc : ∀ j < J, y (cell i j) = x (cell i j)) (j : ℕ) (hj : j ≤ J) :
    height x (i + 1) j = height x i j + column i j y (bot i) ∧
      ∀ j' < j, height x (i + 1) (j' + 1) = height x (i + 1) j' + column i j y (left j') := by
  induction j with
  | zero => exact ⟨hb, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨b, d⟩ := ih (by omega)
    have l := ha j (by omega)
    have el0 : column i j y (left j) = y (left j) := by
      refine column_other i j y _ (by simp [bot, left]) (fun j' h e => ?_)
        fun j' h => by simp [left, cell]
      have := (ofNat_inj (k := n) (by omega) (by omega)).1 (Sum.inl.inj (Sum.inr.inj e))
      omega
    have ec0 : column i j y (cell i j) = x (cell i j) := by
      rw [← hc j (by omega)]
      refine column_other i j y _ (by simp [bot, cell]) (fun j' h => by simp [left, cell])
        fun j' h e => ?_
      have e := (Prod.ext_iff.1 (Sum.inr.inj (Sum.inr.inj e))).2
      have := (ofNat_inj (k := n) (by omega) (by omega)).1 e
      omega
    set z := column i j y with hz
    have eb : column i (j + 1) y (bot i) = z (cell i j) + (z (bot i) - z (left j)) := by
      simp [column, ← hz, turn, corner, bot, left, cell]
    have el : column i (j + 1) y (left j) = z (cell i j) + (z (left j) - z (bot i)) := by
      simp [column, ← hz, turn, corner, bot, left, cell]
    have top : height x (i + 1) (j + 1) =
        max (height x i (j + 1)) (height x (i + 1) j) + x (cell i j) := by rw [height]
    refine ⟨by rw [eb]; omega, fun j' hj' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h1 | rfl
    · have o : column i (j + 1) y (left j') = z (left j') := by
        rw [column, ← hz]
        refine turn_other z (by simp [bot, left]) (fun e => ?_) (by simp [left, cell])
        have := (ofNat_inj (k := n) (by omega) (by omega)).1 (Sum.inl.inj (Sum.inr.inj e))
        omega
      rw [o]; exact d j' h1
    · rw [el]; omega

/-- The state after i columns of a staircase with antitone heights. -/
structure Stairs (x y : Slot m n → ℕ) (h : ℕ → ℕ) (i : ℕ) : Prop where
  steps : ∀ i' < i, height x (i' + 1) (h i') = height x i' (h i') + y (bot i')
  risers : ∀ i' ≤ i, ∀ j ≤ n, (i' = 0 ∨ j < h (i' - 1)) → (i' = i ∨ h i' ≤ j) →
    height x i' (j + 1) = height x i' j + y (left j)
  bots : ∀ i', i ≤ i' → i' ≤ m → y (bot i') = x (bot i')
  cells : ∀ i' j', i ≤ i' → i' ≤ m → j' ≤ n → y (cell i' j') = x (cell i' j')

lemma stairs_state (x : Slot m n → ℕ) (h : ℕ → ℕ) (ha : Antitone h) (hn : ∀ i, h i ≤ n + 1)
    (i : ℕ) (hi : i ≤ m + 1) : Stairs x (stairs h i x) h i := by
  induction i with
  | zero =>
    refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun i' h1 j _ _ _ => ?_, fun _ _ _ => rfl,
      fun _ _ _ _ _ => rfl⟩
    obtain rfl := Nat.le_zero.1 h1
    rw [height]; rfl
  | succ i ih =>
    have a := ih (by omega)
    set y := stairs h i x with hy
    have bi : height x (i + 1) 0 = height x i 0 + y (bot i) := by
      rw [a.bots i le_rfl (by omega), height]
    have r := column_reads x y i (h i) (hn i)
      (fun j hj => a.risers i le_rfl j (by have := hn i; omega)
        (by
          rcases Nat.eq_zero_or_pos i with e | e
          · exact .inl e
          · exact .inr (hj.trans_le (ha (Nat.sub_le i 1)))) (.inl rfl)) bi
      (fun j hj => a.cells i j le_rfl (by omega) (by have := hn i; omega)) (h i) le_rfl
    have ob (i' : ℕ) (h1 : i' ≤ m) (h2 : i' ≠ i) : column i (h i) y (bot i') = y (bot i') := by
      refine column_other i _ y _ (fun e => h2 ?_) (fun _ _ => by simp [bot, left])
        fun _ _ => by simp [bot, cell]
      exact (ofNat_inj h1 (by omega)).1 (Sum.inl.inj e)
    have ol (j : ℕ) (h1 : j ≤ n) (h2 : h i ≤ j) : column i (h i) y (left j) = y (left j) := by
      refine column_other i _ y _ (by simp [bot, left]) (fun j' h3 e => ?_)
        fun _ _ => by simp [left, cell]
      have := (ofNat_inj h1 (by omega)).1 (Sum.inl.inj (Sum.inr.inj e))
      omega
    have oc (i' j : ℕ) (h1 : i' ≤ m) (h2 : i' ≠ i) :
        column i (h i) y (cell i' j) = y (cell i' j) := by
      refine column_other i _ y _ (by simp [bot, cell]) (fun _ _ => by simp [left, cell])
        fun j' _ e => h2 ?_
      exact (ofNat_inj h1 (by omega)).1 (Prod.ext_iff.1 (Sum.inr.inj (Sum.inr.inj e))).1
    change Stairs x (column i (h i) y) h (i + 1)
    refine ⟨fun i' h1 => ?_, fun i' h1 j h2 h3 h4 => ?_, fun i' h1 h2 => ?_,
      fun i' j' h1 h2 h3 => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h2 | rfl
      · rw [ob i' (by omega) (by omega)]; exact a.steps i' h2
      · exact r.1
    · rcases Nat.lt_or_eq_of_le h1 with h5 | rfl
      · have h4 : h i' ≤ j := by omega
        rw [ol j h2 ((ha (by omega : i' ≤ i)).trans h4)]
        exact a.risers i' (by omega) j h2 h3 (.inr h4)
      · refine r.2 j ?_
        rcases h3 with h3 | h3
        · omega
        · simpa using h3
    · rw [ob i' h2 (by omega)]; exact a.bots i' (by omega) h2
    · rw [oc i' j' h2 (by omega)]; exact a.cells i' j' (by omega) h2 h3

/-- The column heights below the antidiagonal that starts at (p, q). -/
def diag (p q i : ℕ) : ℕ := q - (i + 1 - p)

/-- **The height along an antidiagonal.** After the moves below it, one step to the right and down
gains a bottom coordinate and loses a left one. -/
theorem diag_reads (x : Slot m n → ℕ) {p q b : ℕ} (hp : p + b ≤ m + 1) (hb : b ≤ q)
    (hq : q ≤ n + 1) (k : ℕ) (hk : k ≤ b) :
    height x (p + k) (q - k) +
        ∑ i ∈ Finset.range k, stairs (diag p q) (p + b) x (left (q - 1 - i)) =
      height x p q + ∑ i ∈ Finset.range k, stairs (diag p q) (p + b) x (bot (p + i)) := by
  have s := stairs_state x (diag p q) (fun i j h => by unfold diag; omega)
    (fun i => by unfold diag; omega) (p + b) hp
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    have a := s.steps (p + k) (by omega)
    have d : diag p q (p + k) = q - 1 - k := by unfold diag; omega
    have c := s.risers (p + k) (by omega) (q - 1 - k) (by omega)
      (by
        rcases Nat.eq_zero_or_pos (p + k) with e | e
        · exact .inl e
        · refine .inr ?_
          unfold diag; omega) (.inr d.le)
    rw [d] at a
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc p,
      show q - (k + 1) = q - 1 - k by omega]
    rw [show q - 1 - k + 1 = q - k by omega] at c
    omega

end TetrominoDeposition.Goe.GeoTail
