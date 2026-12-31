/-
Le Chen. Proofs of two statements without probability for the geometric model: the row after L
layers is the maximum of the passages over the starts, and crossing passages are at most the
uncrossed ones. Both are inductions on the number of levels, by the last step.
-/
module

public import TetrominoDeposition.Goe.GeoLayerTarget
public import TetrominoDeposition.Goe.GeoEstimateTarget

set_option autoImplicit false

open Set
open TetrominoDeposition.Goe.ExpLayer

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
private lemma raise_le (h : i + 1 ≤ j) :
    passage w i l L (j - 1) + w (j, l + L + 1) ≤ passage w i l (L + 1) j := by
  rw [passage]
  split_ifs with a b
  · omega
  · exact le_rfl
  · exact Nat.add_le_add_right (le_max_right _ _) _

/-- The last step comes from a reachable label, j or j - 1. -/
private lemma last_step (h1 : i ≤ j) (h2 : j ≤ i + L + 1) : ∃ a, i ≤ a ∧ a ≤ i + L ∧
    (a = j ∨ a = j - 1) ∧ passage w i l (L + 1) j = passage w i l L a + w (j, l + L + 1) := by
  rw [passage]
  split_ifs with a b
  · exact ⟨j, by omega, by omega, .inl rfl, rfl⟩
  · exact ⟨j - 1, by omega, by omega, .inr rfl, rfl⟩
  · rcases max_choice (passage w i l L j) (passage w i l L (j - 1)) with h | h
    · exact ⟨j, by omega, by omega, .inl rfl, by rw [h]⟩
    · exact ⟨j - 1, by omega, by omega, .inr rfl, by rw [h]⟩

/-- A step from a reachable label. -/
private lemma step_le {a : ℤ} (h1 : i ≤ a) (h2 : a ≤ i + L) (h : a = j ∨ a = j - 1) :
    passage w i l L a + w (j, l + L + 1) ≤ passage w i l (L + 1) j := by
  rcases h with rfl | rfl
  · exact keep_le h2
  · exact raise_le (by omega)

/-- **A row is a maximum over the starts.** -/
public theorem rowMaximum_geo : RowMaximum := by
  intro W w L
  induction L with
  | zero =>
    intro j
    simp [rows, passage]
  | succ L ih =>
    intro j
    have hw : w (j, (0 : ℤ) + L + 1) = w (j, L + 1) := by rw [zero_add]
    have hrow : rows W (layersOf w) (L + 1) (-j) =
        max (rows W (layersOf w) L (-j)) (rows W (layersOf w) L (-(j - 1))) + w (j, L + 1) := by
      rw [rows, ExpLayer.up, layersOf, neg_neg, neg_sub, sub_eq_neg_add]
    rw [hrow]
    constructor
    · have key (a : ℤ) (ha : a = j ∨ a = j - 1)
          (hm : max (rows W (layersOf w) L (-j)) (rows W (layersOf w) L (-(j - 1))) =
            rows W (layersOf w) L (-a)) :
          max (rows W (layersOf w) L (-j)) (rows W (layersOf w) L (-(j - 1))) + w (j, L + 1) ∈
            (fun i => W (-i) + (passage w i 0 (L + 1) j : ℝ)) '' Icc (j - (L + 1 : ℕ)) j := by
        obtain ⟨i, ⟨h1, h2⟩, h3⟩ := (ih a).1
        refine ⟨i, ⟨by push_cast; omega, by omega⟩, le_antisymm ?_ ?_⟩
        · obtain ⟨b, b1, b2, b3, b4⟩ := last_step (w := w) (l := 0) (i := i) (j := j) (L := L)
            (by omega) (by omega)
          have h4 : W (-i) + (passage w i 0 L b : ℝ) ≤ rows W (layersOf w) L (-b) :=
            (ih b).2 ⟨i, ⟨by omega, b1⟩, rfl⟩
          have h5 : rows W (layersOf w) L (-b) ≤
              max (rows W (layersOf w) L (-j)) (rows W (layersOf w) L (-(j - 1))) := by
            rcases b3 with rfl | rfl
            · exact le_max_left _ _
            · exact le_max_right _ _
          simp only [b4, hw, Nat.cast_add]
          linarith
        · have h4 := step_le (w := w) (l := 0) h2 (by omega : a ≤ i + L) ha
          rw [hw] at h4
          have h5 : (passage w i 0 L a : ℝ) + w (j, L + 1) ≤ passage w i 0 (L + 1) j := by
            exact_mod_cast h4
          simp only at h3 ⊢
          rw [hm, ← h3]
          linarith
      rcases max_choice (rows W (layersOf w) L (-j)) (rows W (layersOf w) L (-(j - 1))) with h | h
      · exact key j (.inl rfl) h
      · exact key (j - 1) (.inr rfl) h
    · rintro _ ⟨i, ⟨h1, h2⟩, rfl⟩
      push_cast at h1
      obtain ⟨b, b1, b2, b3, b4⟩ := last_step (w := w) (l := 0) (i := i) (j := j) (L := L)
        h2 (by omega)
      have h4 : W (-i) + (passage w i 0 L b : ℝ) ≤ rows W (layersOf w) L (-b) :=
        (ih b).2 ⟨i, ⟨by omega, b1⟩, rfl⟩
      have h5 : rows W (layersOf w) L (-b) ≤
          max (rows W (layersOf w) L (-j)) (rows W (layersOf w) L (-(j - 1))) := by
        rcases b3 with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      simp only [b4, hw, Nat.cast_add]
      linarith

/-- Crossing for the passages themselves. -/
private lemma cross_nat (w : Weights) (l : ℤ) {i i' : ℤ} (hi : i ≤ i') (L : ℕ) :
    ∀ j j' : ℤ, j ≤ j' → i' ≤ j → j' ≤ i + L →
      passage w i l L j' + passage w i' l L j ≤ passage w i l L j + passage w i' l L j' := by
  induction L with
  | zero => intro j j' _ _ _; simp [passage]
  | succ L ih =>
    intro j j' hj h1 h2
    push_cast at h2
    rcases hj.eq_or_lt with rfl | hj
    · rfl
    obtain ⟨a', a1, a2, a3, a4⟩ := last_step (w := w) (l := l) (i := i) (j := j') (L := L)
      (by omega) (by omega)
    obtain ⟨a, b1, b2, b3, b4⟩ := last_step (w := w) (l := l) (i := i') (j := j) (L := L)
      h1 (by omega)
    have e := ih a a' (by omega) b1 a2
    have e1 := step_le (w := w) (l := l) (i := i) (L := L) (by omega) (by omega) b3
    have e2 := step_le (w := w) (l := l) (i := i') (L := L) (by omega) (by omega) a3
    omega

/-- **Crossing.** -/
public theorem crossing_geo : Crossing := by
  intro w i i' l j j' L hi hj _ _ h3 h4
  have h : (passage w i l L j' : ℝ) + passage w i' l L j ≤
      passage w i l L j + passage w i' l L j' := by
    exact_mod_cast cross_nat w l hi L j j' hj h4.1 h3.2
  unfold centred
  linarith

end Geo
end TetrominoDeposition.Goe
