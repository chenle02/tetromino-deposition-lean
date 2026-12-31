/-
Le Chen. T:goe-flat by the short route, no probability: a passage whose maximal
paths miss two walls reads only the weights between them, and the passages along a wall are
bounded from below through a dyadic grid.
-/
module

public import TetrominoDeposition.Goe.GeoPair

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Goe
namespace Geo

/-- The wall through the label β at the level zero, along the ray of slope 1/3. -/
def wall (β n : ℤ) : ℤ := n / 3 + β

lemma wall_reach (β n : ℤ) (L : ℕ) : Reach (wall β n) L (wall β (n + L)) := by
  unfold wall Reach; omega

/-! ### One step -/

lemma passage_succ (w : Weights) (i l : ℤ) (L : ℕ) (j : ℤ) : passage w i l (L + 1) j =
    (if j = i then passage w i l L j
      else if j = i + L + 1 then passage w i l L (j - 1)
      else max (passage w i l L j) (passage w i l L (j - 1))) + w (j, l + L + 1) := rfl

lemma step_le (w : Weights) {i l : ℤ} {L : ℕ} {j j' : ℤ} (hr : Reach i L j')
    (h : j = j' ∨ j = j' + 1) :
    passage w i l L j' + w (j, l + L + 1) ≤ passage w i l (L + 1) j := by
  obtain ⟨h₁, h₂⟩ := hr
  rw [passage_succ]
  refine Nat.add_le_add_right ?_ _
  split_ifs with a b
  · rw [show j' = j by omega]
  · rw [show j' = j - 1 by omega]
  · rcases h with rfl | rfl
    · exact le_max_left _ _
    · rw [add_sub_cancel_right]; exact le_max_right _ _

lemma step_eq (w : Weights) {i l : ℤ} {L : ℕ} {j : ℤ} (hr : Reach i (L + 1) j) :
    ∃ j', Reach i L j' ∧ (j = j' ∨ j = j' + 1) ∧
      passage w i l (L + 1) j = passage w i l L j' + w (j, l + L + 1) := by
  obtain ⟨h₁, h₂⟩ := hr
  push_cast at h₂
  rw [passage_succ]
  unfold Reach
  split_ifs with a b
  · exact ⟨j, by omega, .inl rfl, rfl⟩
  · exact ⟨j - 1, by omega, by omega, rfl⟩
  · rcases le_total (passage w i l L j) (passage w i l L (j - 1)) with h | h
    · exact ⟨j - 1, by omega, by omega, by rw [max_eq_right h]⟩
    · exact ⟨j, by omega, .inl rfl, by rw [max_eq_left h]⟩

/-! ### Confinement -/

/-- If no maximal path from i to j meets either wall, and the weights agree between the walls, then
the second passage is at least the first. -/
lemma confined {w w' : Weights} {i β γ : ℤ} (hi : β < i ∧ i < γ)
    (agree : ∀ r n : ℤ, 0 < n → wall β n < r → r < wall γ n → w (r, n) = w' (r, n)) :
    ∀ (L : ℕ) (j : ℤ), Reach i L j → wall β L < j → j < wall γ L →
      (∀ l M : ℕ, l + M = L → ∀ r, r = wall β l ∨ r = wall γ l → Reach i l r → Reach r M j →
        passage w i 0 l r + passage w r l M j < passage w i 0 L j) →
      passage w i 0 L j ≤ passage w' i 0 L j := by
  intro L
  induction L with
  | zero => intros; exact le_rfl
  | succ L ih =>
    intro j hr h₁ h₂ miss
    obtain ⟨j', r', hj, e⟩ := step_eq w (l := 0) hr
    have last : passage w j' L 1 j = w (j, 0 + L + 1) := by
      rcases hj with rfl | rfl <;> simp [passage]
    have off : ¬ (j' = wall β L ∨ j' = wall γ L) := fun h => by
      have := miss L 1 rfl j' h r' (by unfold Reach; omega)
      rw [last, e] at this
      exact lt_irrefl _ this
    push_cast at h₁ h₂
    have in₁ : wall β L < j' ∧ j' < wall γ L := by unfold wall at *; omega
    have go := ih j' r' in₁.1 in₁.2 fun l M hl r hr' a b => by
      have m₁ := miss l (M + 1) (by omega) r hr' a (by unfold Reach at *; push_cast; omega)
      have m₂ := step_le w (l := l) b hj
      rw [show (l : ℤ) + M + 1 = 0 + L + 1 by omega] at m₂
      rw [e] at m₁
      omega
    have same := agree j (0 + L + 1) (by omega) (by rw [zero_add]; exact h₁)
      (by rw [zero_add]; exact h₂)
    have := step_le w' (l := 0) r' hj
    rw [e, same]
    omega

/-! ### Superadditivity -/

lemma super_add (hC : PassageComposition) (w : Weights) {i r j : ℤ} (l : ℤ) {L M : ℕ}
    (h₁ : Reach i L r) (h₂ : Reach r M j) :
    centred w i l L r + centred w r (l + L) M j ≤ centred w i l (L + M) j :=
  (hC w i l j L M (h₁.1.trans h₂.1) (by linarith [h₁.2, h₂.2])).2
    ⟨r, ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩, rfl⟩

/-- The passage along the wall over len levels, from the level s + n. -/
def along (w : Weights) (β s : ℤ) (n len : ℕ) : ℝ :=
  centred w (wall β (s + n)) (s + n) len (wall β (s + n + len))

lemma along_zero (w : Weights) (β s : ℤ) (n : ℕ) : along w β s n 0 = 0 := by
  simp [along, centred, passage]

lemma along_add (hC : PassageComposition) (w : Weights) (β s : ℤ) (n a b : ℕ) :
    along w β s n a + along w β s (n + a) b ≤ along w β s n (a + b) := by
  have h := super_add hC w (s + n) (wall_reach β (s + n) a) (wall_reach β (s + n + a) b)
  unfold along
  rw [show s + ((n + a : ℕ) : ℤ) = s + n + a by push_cast; ring,
    show s + (n : ℤ) + ((a + b : ℕ) : ℤ) = s + n + a + b by push_cast; ring]
  exact h

/-- If a maximal path meets the wall, the passage is bounded by two passages to its ends. -/
lemma hit (hC : PassageComposition) (w : Weights) {i j β : ℤ} {l M N : ℕ}
    (h₁ : Reach i l (wall β l)) (h₂ : Reach (wall β l) M j) (hN : l ≤ N) :
    centred w i 0 l (wall β l) + centred w (wall β l) l M j ≤
      centred w i 0 N (wall β N) +
        centred w (wall β (-(l + M : ℕ))) (-(l + M : ℕ)) (2 * (l + M)) j -
        along w β (-(l + M : ℕ)) 0 (2 * l + M) -
          along w β (-(l + M : ℕ)) (2 * l + M) (N - l) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hN
  have a₁ := super_add hC w 0 h₁ (wall_reach β l K)
  have b := wall_reach β (-(l + M : ℕ)) (2 * l + M)
  have e : (-((l + M : ℕ) : ℤ)) + ((2 * l + M : ℕ) : ℤ) = l := by push_cast; ring
  rw [e] at b
  have a₂ := super_add hC w (-(l + M : ℕ)) b h₂
  rw [e] at a₂
  rw [zero_add] at a₁
  unfold along
  rw [e, Nat.cast_zero, add_zero, e, Nat.add_sub_cancel_left,
    show 2 * (l + M) = 2 * l + M + M by ring, show ((l + K : ℕ) : ℤ) = l + K by push_cast; rfl]
  linarith

/-! ### Chaining over a dyadic grid -/

section

variable {f : ℕ → ℕ → ℝ} {g G : ℕ → ℝ} {A : ℕ} (zero : ∀ n, f n 0 = 0)
  (add : ∀ n a b, f n a + f (n + a) b ≤ f n (a + b))
  (piece : ∀ a k, a ≤ A → k < 2 ^ (A - a) → -g a ≤ f (k * 2 ^ a) (2 ^ a))
  (g₀ : ∀ a, 0 ≤ g a) (first : g 0 ≤ G 0) (grow : ∀ a, a < A → G a + g a ≤ G (a + 1))

include zero add piece g₀ first grow

lemma chain : ∀ a k, a ≤ A → k < 2 ^ (A - a) → ∀ m l, m + l = 2 ^ a →
    -G a ≤ f (k * 2 ^ a) m ∧ -G a ≤ f (k * 2 ^ a + m) l := by
  intro a
  induction a with
  | zero =>
    intro k ha hk m l h
    have p := piece 0 k ha hk
    have := g₀ 0
    simp only [pow_zero, mul_one] at p h ⊢
    have : (m = 0 ∧ l = 1) ∨ (m = 1 ∧ l = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [zero, add_zero]; constructor <;> linarith
    · rw [zero]; constructor <;> linarith
  | succ a ih =>
    intro k ha hk m l h
    have e : A - a = A - (a + 1) + 1 := by omega
    have k₁ : 2 * k < 2 ^ (A - a) := by rw [e, pow_succ]; omega
    have k₂ : 2 * k + 1 < 2 ^ (A - a) := by rw [e, pow_succ]; omega
    have s₁ : k * 2 ^ (a + 1) = 2 * k * 2 ^ a := by rw [pow_succ]; ring
    have s₂ : (2 * k + 1) * 2 ^ a = 2 * k * 2 ^ a + 2 ^ a := by ring
    have p₁ := piece a _ (by omega) k₁
    have p₂ := piece a _ (by omega) k₂
    have gr := grow a (by omega)
    have gp := g₀ a
    rw [pow_succ] at h
    rw [s₁]
    rcases le_total m (2 ^ a) with hm | hm
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hm
      have i₁ := ih _ (by omega) k₁ m q hq.symm
      refine ⟨by linarith [i₁.1], ?_⟩
      have := add (2 * k * 2 ^ a + m) q (2 ^ a)
      rw [add_assoc, ← hq, ← s₂, show q + 2 ^ a = l by omega] at this
      linarith [i₁.2]
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
      have i₂ := ih _ (by omega) k₂ q l (by omega)
      rw [s₂] at i₂
      have := add (2 * k * 2 ^ a) (2 ^ a) q
      refine ⟨by linarith [i₂.1], ?_⟩
      rw [← add_assoc]
      linarith [i₂.2]

end

end Geo
end TetrominoDeposition.Goe
