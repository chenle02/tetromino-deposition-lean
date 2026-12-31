/-
Le Chen. Mixing two block vectors: the coordinates below i from the first, the rest from the
second. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FreshIntervals.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.LateUpper

variable {k : ℕ} {E : Type*}

/-- Coordinates below i from w, the others from x. -/
def mix (i : ℕ) (w x : Fin k → E) : Fin k → E := fun j => if j.val < i then w j else x j

lemma mix_zero (w x : Fin k → E) : mix 0 w x = x := by
  funext j; simp [mix]

lemma mix_of_le {i : ℕ} (h : k ≤ i) (w x : Fin k → E) : mix i w x = w := by
  funext j; simp [mix, lt_of_lt_of_le j.2 h]

/-- Exchanging coordinate i moves the cut from i to i+1. -/
lemma mix_swap (i : Fin k) (p : (Fin k → E) × (Fin k → E)) :
    mix (i.val + 1) (Intervals.swapAt i p).1 (Intervals.swapAt i p).2 = mix i p.1 p.2 := by
  funext j
  simp only [mix, Intervals.swapAt]
  rcases lt_trichotomy j.val i.val with h | h | h
  · have hj : j ≠ i := Fin.ne_of_lt h
    simp [h, Nat.lt_succ_of_lt h, Function.update_of_ne hj]
  · have hj : j = i := Fin.ext h
    subst hj; simp
  · have hj : j ≠ i := (Fin.ne_of_lt h).symm
    simp [Nat.not_lt.2 (Nat.succ_le_of_lt h), Nat.not_lt.2 h.le, Function.update_of_ne hj]

lemma mix_swap' (i : Fin k) (p : (Fin k → E) × (Fin k → E)) :
    mix i (Intervals.swapAt i p).1 (Intervals.swapAt i p).2 = mix (i.val + 1) p.1 p.2 := by
  funext j
  simp only [mix, Intervals.swapAt]
  rcases lt_trichotomy j.val i.val with h | h | h
  · have hj : j ≠ i := Fin.ne_of_lt h
    simp [h, Nat.lt_succ_of_lt h, Function.update_of_ne hj]
  · have hj : j = i := Fin.ext h
    subst hj; simp
  · have hj : j ≠ i := (Fin.ne_of_lt h).symm
    simp [Nat.not_lt.2 (Nat.succ_le_of_lt h), Nat.not_lt.2 h.le, Function.update_of_ne hj]

/-- The mixed vector reads w only at coordinates below i. -/
lemma mix_congr {i : ℕ} {w w' : Fin k → E} (h : ∀ j : Fin k, j.val < i → w j = w' j)
    (x : Fin k → E) : mix i w x = mix i w' x := by
  funext j; by_cases hj : j.val < i <;> simp [mix, hj, h j]

lemma swapAt_fst_of_lt {i j : Fin k} (h : j.val < i.val) (p : (Fin k → E) × (Fin k → E)) :
    (Intervals.swapAt i p).1 j = p.1 j := by
  simp [Intervals.swapAt, Function.update_of_ne (Fin.ne_of_lt h)]

variable [MeasurableSpace E]

/-- If every exchange preserves Q ⊗ Q, so does every mixture. -/
lemma mix_preserving (Q : Measure (Fin k → E)) [IsProbabilityMeasure Q]
    (hσ : ∀ i : Fin k, MeasurePreserving (Intervals.swapAt i) (Q.prod Q) (Q.prod Q))
    (i : ℕ) : MeasurePreserving (fun p : (Fin k → E) × (Fin k → E) => mix i p.1 p.2)
      (Q.prod Q) Q := by
  suffices key : ∀ m i, k - i = m →
      MeasurePreserving (fun p : (Fin k → E) × (Fin k → E) => mix i p.1 p.2) (Q.prod Q) Q from
    key _ i rfl
  intro m
  induction m with
  | zero =>
    intro i hi
    have hk : k ≤ i := by omega
    simp only [mix_of_le hk]
    exact measurePreserving_fst
  | succ m ih =>
    intro i hi
    have hk : i < k := by omega
    have e : (fun p : (Fin k → E) × (Fin k → E) => mix i p.1 p.2) =
        (fun p : (Fin k → E) × (Fin k → E) => mix (i + 1) p.1 p.2) ∘
          Intervals.swapAt ⟨i, hk⟩ := by
      funext p; exact (mix_swap ⟨i, hk⟩ p).symm
    rw [e]
    exact (ih (i + 1) (by omega)).comp (hσ ⟨i, hk⟩)

end TetrominoDeposition.Ring.LateUpper
