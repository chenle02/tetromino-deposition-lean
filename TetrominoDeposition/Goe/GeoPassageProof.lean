/-
Le Chen. Proofs of the two identities without probability for the geometric model: the flat
passage time is a maximum of centred passages, and passages compose at a middle level. Both
are inductions on the number of steps, from three facts about one step.
-/
module

public import TetrominoDeposition.Goe.GeoModelTarget

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Goe
namespace Geo

variable {w : Weights} {i l j : ℤ} {L : ℕ}

/-- A step that keeps the label. -/
private lemma keep_le (h : j ≤ i + L) :
    passage w i l L j + w (j, l + L + 1) ≤ passage w i l (L + 1) j := by
  rw [passage]
  split_ifs with a b
  · exact le_rfl
  · omega
  · exact Nat.add_le_add_right (le_max_left _ _) _

/-- A step that raises the label. -/
private lemma raise_le (h1 : i + 1 ≤ j) :
    passage w i l L (j - 1) + w (j, l + L + 1) ≤ passage w i l (L + 1) j := by
  rw [passage]
  split_ifs with a b
  · omega
  · exact le_rfl
  · exact Nat.add_le_add_right (le_max_right _ _) _

/-- The last step is one of the two. -/
private lemma last_step (h1 : i ≤ j) (h2 : j ≤ i + L + 1) :
    (j ≤ i + L ∧ passage w i l (L + 1) j = passage w i l L j + w (j, l + L + 1)) ∨
      (i + 1 ≤ j ∧ passage w i l (L + 1) j = passage w i l L (j - 1) + w (j, l + L + 1)) := by
  rw [passage]
  split_ifs with a b
  · exact .inl ⟨by omega, rfl⟩
  · exact .inr ⟨by omega, rfl⟩
  · rcases max_choice (passage w i l L j) (passage w i l L (j - 1)) with h | h
    · exact .inl ⟨by omega, by rw [h]⟩
    · exact .inr ⟨by omega, by rw [h]⟩

/-- The flat passage time in integers. -/
private lemma flat_nat (w : Weights) (k : ℕ) : ∀ j : ℤ,
    (∀ i, j - k ≤ i → i ≤ j → (passage w i 0 k j : ℤ) + k ≤ flatTime w k j + (j - i)) ∧
      ∃ i, j - k ≤ i ∧ i ≤ j ∧ (flatTime w k j : ℤ) + (j - i) ≤ passage w i 0 k j + k := by
  induction k with
  | zero =>
    intro j
    refine ⟨fun i h1 h2 => ?_, j, by simp, le_rfl, by simp [flatTime, passage]⟩
    simp only [passage, flatTime]
    omega
  | succ k ih =>
    intro j
    have hw : w (j, (0 : ℤ) + k + 1) = w (j, k + 1) := by rw [zero_add]
    constructor
    · intro i h1 h2
      simp only [flatTime]
      rcases last_step (w := w) (l := 0) h2 (by omega : j ≤ i + k + 1) with ⟨h, e⟩ | ⟨h, e⟩
      · have := (ih j).1 i (by omega) h2
        omega
      · have := (ih (j - 1)).1 i (by omega) (by omega)
        omega
    · simp only [flatTime]
      rcases le_total (flatTime w k (j - 1)) (flatTime w k j + 1) with h | h
      · obtain ⟨i, h1, h2, h3⟩ := (ih j).2
        have := keep_le (w := w) (l := 0) (by omega : j ≤ i + k)
        exact ⟨i, by omega, h2, by omega⟩
      · obtain ⟨i, h1, h2, h3⟩ := (ih (j - 1)).2
        have := raise_le (w := w) (l := 0) (L := k) (by omega : i + 1 ≤ j)
        exact ⟨i, by omega, by omega, by omega⟩

/-- **The flat start is a maximum of centred passages.** -/
public theorem flatMaximum : FlatMaximum := by
  intro w k j
  have key := flat_nat w k j
  have up (i : ℤ) (h1 : j - k ≤ i) (h2 : i ≤ j) :
      centred w i 0 k j ≤ flatTime w k j - 3 * k := by
    have : (passage w i 0 k j : ℝ) + k ≤ flatTime w k j + (j - i) := by
      exact_mod_cast key.1 i h1 h2
    unfold centred
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨i, h1, h2, h3⟩ := key.2
    refine ⟨i, ⟨h1, h2⟩, le_antisymm (up i h1 h2) ?_⟩
    have : (flatTime w k j : ℝ) + (j - i) ≤ passage w i 0 k j + k := by exact_mod_cast h3
    unfold centred
    linarith
  · rintro _ ⟨i, ⟨h1, h2⟩, rfl⟩
    exact up i h1 h2

/-- The composition in natural numbers. -/
private lemma compose_nat (w : Weights) (i l : ℤ) (L M : ℕ) :
    ∀ j : ℤ, i ≤ j → j ≤ i + (L + M) →
      (∀ r, i ≤ r → r ≤ i + L → r ≤ j → j ≤ r + M →
        passage w i l L r + passage w r (l + L) M j ≤ passage w i l (L + M) j) ∧
      ∃ r, i ≤ r ∧ r ≤ i + L ∧ r ≤ j ∧ j ≤ r + M ∧
        passage w i l (L + M) j ≤ passage w i l L r + passage w r (l + L) M j := by
  induction M with
  | zero =>
    intro j h1 h2
    refine ⟨fun r _ _ h3 h4 => ?_, j, h1, by simpa using h2, le_rfl, by simp, by simp [passage]⟩
    obtain rfl : r = j := by omega
    simp [passage]
  | succ M ih =>
    intro j h1 h2
    have hw : w (j, l + ((L + M : ℕ) : ℤ) + 1) = w (j, l + L + M + 1) := by
      congr 2
      push_cast
      ring
    rw [← add_assoc L M 1]
    constructor
    · intro r a1 a2 a3 a4
      rcases last_step (w := w) (l := l + L) a3 (by omega : j ≤ r + M + 1) with
        ⟨h, e⟩ | ⟨h, e⟩
      · have := (ih j h1 (by omega)).1 r a1 a2 a3 h
        have := keep_le (w := w) (i := i) (l := l) (j := j) (L := L + M) (by omega)
        omega
      · have := (ih (j - 1) (by omega) (by omega)).1 r a1 a2 (by omega) (by omega)
        have := raise_le (w := w) (l := l) (L := L + M) (by omega : i + 1 ≤ j)
        omega
    · rcases last_step (w := w) (l := l) (L := L + M) h1 (by omega) with ⟨h, e⟩ | ⟨h, e⟩
      · obtain ⟨r, a1, a2, a3, a4, a5⟩ := (ih j h1 (by omega)).2
        have := keep_le (w := w) (l := l + L) a4
        exact ⟨r, a1, a2, a3, by omega, by omega⟩
      · obtain ⟨r, a1, a2, a3, a4, a5⟩ := (ih (j - 1) (by omega) (by omega)).2
        have := raise_le (w := w) (l := l + L) (L := M) (by omega : r + 1 ≤ j)
        exact ⟨r, a1, a2, by omega, by omega, by omega⟩

/-- **The passage composes** at a middle level. -/
public theorem passageComposition : PassageComposition := by
  intro w i l j L M h1 h2
  have key := compose_nat w i l L M j h1 h2
  have up (r : ℤ) (a1 : i ≤ r) (a2 : r ≤ i + L) (a3 : r ≤ j) (a4 : j ≤ r + M) :
      centred w i l L r + centred w r (l + L) M j ≤ centred w i l (L + M) j := by
    have : (passage w i l L r : ℝ) + passage w r (l + L) M j ≤ passage w i l (L + M) j := by
      exact_mod_cast key.1 r a1 a2 a3 a4
    unfold centred
    push_cast
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨r, a1, a2, a3, a4, a5⟩ := key.2
    refine ⟨r, ⟨a1, a2, a3, a4⟩, le_antisymm (up r a1 a2 a3 a4) ?_⟩
    have : (passage w i l (L + M) j : ℝ) ≤ passage w i l L r + passage w r (l + L) M j := by
      exact_mod_cast a5
    unfold centred
    push_cast
    linarith
  · rintro _ ⟨r, ⟨a1, a2, a3, a4⟩, rfl⟩
    exact up r a1 a2 a3 a4

end Geo
end TetrominoDeposition.Goe
