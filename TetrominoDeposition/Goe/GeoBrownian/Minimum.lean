/- Le Chen. The passage in GeoModelTarget counts arrivals. At each cut we add that vertex's
weight to the row value so the one-step comparison for departures uses the arrival recurrence. -/
module

public import TetrominoDeposition.Goe.GeoLayerTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo

namespace Reverse

variable {w : Weights} {F : ℕ → ℤ → ℝ} {L : ℕ}

def Adjacent (w : Weights) (F : ℕ → ℤ → ℝ) (L : ℕ) : Prop :=
  ∀ k < L, ∀ j, F k j + w (j,k) = min (F (k+1) j) (F (k+1) (j+1))

private lemma bound (h : Adjacent w F L) (i : ℤ) (k : ℕ) (hk : k ≤ L)
    (j : ℤ) (hj : j ∈ Icc i (i + k)) :
    F 0 i + w (i,0) + passage w i 0 k j ≤ F k j + w (j,k) := by
  induction k generalizing j with
  | zero =>
    have : j = i := by simpa using hj
    simp [this, passage]
  | succ k ih =>
    obtain ⟨hl,hr⟩ := hj
    have a (hij : j ≤ i + k) :
        F 0 i + w (i,0) + passage w i 0 k j ≤ F (k+1) j :=
      (ih (by omega) j ⟨hl,hij⟩).trans ((h k hk j).le.trans (min_le_left _ _))
    have b (hij : i < j) :
        F 0 i + w (i,0) + passage w i 0 k (j-1) ≤ F (k+1) j := by
      have t := (ih (by omega) (j-1) ⟨by omega, by omega⟩).trans
        ((h k hk (j-1)).le.trans (min_le_right _ _))
      simpa only [sub_add_cancel] using t
    rw [passage, Nat.cast_add, zero_add, Nat.cast_succ, ← add_assoc]
    refine add_le_add ?_ le_rfl
    split
    · exact a (by omega)
    split
    · exact b (by omega)
    rw [Nat.cast_max, add_max]
    exact max_le (a (by omega)) (b (by omega))

private lemma extend (w : Weights) (i j : ℤ) (k : ℕ) (hj : j ∈ Icc i (i + k))
    (r : ℤ) (hr : r = j ∨ r = j + 1) :
    passage w i 0 k j + w (r,(k:ℤ)+1) ≤ passage w i 0 (k+1) r := by
  obtain ⟨hl,hu⟩ := hj
  rw [passage, zero_add]
  refine Nat.add_le_add ?_ le_rfl
  split
  · rw [show r = j by omega]
  split
  · rw [show r - 1 = j by omega]
  rcases hr with rfl | rfl
  · exact le_max_left _ _
  · rw [add_sub_cancel_right]
    exact le_max_right _ _

private lemma attain (h : Adjacent w F L) (i : ℤ) (k : ℕ) (hk : k ≤ L) :
    ∃ j ∈ Icc i (i + k), F k j + w (j,k) ≤ F 0 i + w (i,0) + passage w i 0 k j := by
  induction k with
  | zero => exact ⟨i, by simp, by simp [passage]⟩
  | succ k ih =>
    obtain ⟨j,hj,he⟩ := ih (by omega)
    obtain ⟨r,hr,hr'⟩ : ∃ r, (r = j ∨ r = j+1) ∧ F (k+1) r = F k j + w (j,k) := by
      rw [h k hk j]
      rcases le_total (F (k+1) j) (F (k+1) (j+1)) with hn|hn
      · exact ⟨j, .inl rfl, (min_eq_left hn).symm⟩
      · exact ⟨j+1, .inr rfl, (min_eq_right hn).symm⟩
    refine ⟨r, by obtain ⟨_,_⟩ := hj; constructor <;> omega, ?_⟩
    have hu : (passage w i 0 k j : ℝ) + w (r,(k:ℤ)+1) ≤ passage w i 0 (k+1) r := by
      exact_mod_cast extend w i j k hj r hr
    rw [hr', Nat.cast_succ]
    linarith only [he, hu]

/-- For every starting label the reverse recurrence gives a minimum, including at L = 0. -/
theorem minimum (h : Adjacent w F L) (i : ℤ) (c : ℝ) :
    IsLeast ((fun j => F L j - 2*L - j - c -
        (centred w i 0 L j + w (i,0) - w (j,L))) '' Icc i (i + L))
      (F 0 i - i - c) := by
  constructor
  · obtain ⟨j,hj,he⟩ := attain h i L le_rfl
    refine ⟨j,hj,?_⟩
    unfold centred
    linarith only [he, bound h i L le_rfl j hj]
  · rintro _ ⟨j,hj,rfl⟩
    unfold centred
    linarith only [bound h i L le_rfl j hj]

lemma adjacent_rows (W : ℤ → ℝ) (η : ℕ → ℤ → ℝ)
    (hw : ∀ k < L, ∀ j, (w (j,k) : ℝ) = backs W η k (-j)) :
    Adjacent w (fun k j => rows W η k (-j)) L := by
  intro k hk j
  dsimp only
  rw [hw k hk j, show -(j+1) = -j - 1 by omega, backs, back, rows]
  ring

end Reverse
end TetrominoDeposition.Goe.Geo
