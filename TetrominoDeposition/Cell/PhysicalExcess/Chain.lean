/-
Le Chen. Select two small gaps at prescribed relative ages on a finite grid. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Base

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.PhysicalExcess

/-- A bounded sum of two means cannot increase by more than λ at every step. -/
private lemma small_step {C τ : ℝ} {K : ℕ} (hK : 2 * (1+C) < (K:ℝ) * τ)
    (g : ℕ → ℝ) (h₀ : -2*C ≤ g 0) (h₁ : g K ≤ 2) :
    ∃ i < K, g (i+1) - g i ≤ τ := by
  by_contra! hf
  have ht (i : ℕ) (hi : i ≤ K) : g 0 + (i:ℝ) * τ ≤ g i := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith only [hf i hi, ih (Nat.le_of_succ_le hi)]
  linarith only [hK, h₀, h₁, ht K le_rfl]

/-- Use two grids with the same multiplier m and initial indices L and R L.
Their sum controls both individual gaps because the gains are nonnegative.
The two grids may coincide. -/
lemma paired_step {K m L R : ℕ} {C τ : ℝ} {f : ℕ → ℝ} {testAt : ℕ → Prop}
    (hK : 2 * (1+C) < (K:ℝ) * τ) (hm : 1 ≤ m) (hR : 1 ≤ R)
    (hb : ∀ j, L ≤ j → j ≤ R * (m^K*L) → -C ≤ f j ∧ f j ≤ 1)
    (hs : ∀ j, L ≤ j → m*j ≤ R * (m^K*L) →
      0 ≤ f (m*j) - f j ∧ (f (m*j) - f j ≤ τ → testAt (m*j))) :
    ∃ j, L ≤ j ∧ R*j ≤ R * (m^K*L) ∧ testAt j ∧ testAt (R*j) := by
  let a (i : ℕ) := m^i*L
  have hlow (i : ℕ) : L ≤ a i := le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ hm)
  have hmono : Monotone a := fun _ _ hh =>
    Nat.mul_le_mul_right L (Nat.pow_le_pow_right hm hh)
  have hr (j : ℕ) : j ≤ R*j := le_mul_of_one_le_left (Nat.zero_le _) hR
  have hd (i : ℕ) (hi : i ≤ K) : -2*C ≤ f (a i) + f (R*a i) ∧
      f (a i) + f (R*a i) ≤ 2 := by
    obtain ⟨h₁,h₂⟩ := hb (a i) (hlow i) ((hmono hi).trans (hr (a K)))
    obtain ⟨h₃,h₄⟩ := hb (R*a i) ((hlow i).trans (hr _)) (Nat.mul_le_mul_left R (hmono hi))
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  obtain ⟨i,hi,hg⟩ := small_step hK (fun i => f (a i) + f (R*a i))
    (hd 0 (Nat.zero_le _)).1 (hd K le_rfl).2
  have he : a (i+1) = m*a i := by simp only [a, pow_succ', mul_assoc]
  have htop : R*a (i+1) ≤ R*a K := Nat.mul_le_mul_left R (hmono hi)
  have htop' := (hr _).trans htop
  refine ⟨a (i+1), hlow _, htop, ?_⟩
  rw [he, mul_left_comm R m] at htop hg ⊢
  rw [he] at htop'
  obtain ⟨hn,hj⟩ := hs (a i) (hlow i) htop'
  obtain ⟨hn',hj'⟩ := hs (R*a i) ((hlow i).trans (hr _)) htop
  exact ⟨hj (by linarith only [hg,hn']), hj' (by linarith only [hg,hn])⟩

end TetrominoDeposition.Cell.PhysicalExcess
