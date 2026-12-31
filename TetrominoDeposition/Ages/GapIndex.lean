/-
Le Chen. Picking a nearly constant energy block between consecutive width levels. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RatioPlateauStep

@[expose] public section
noncomputable section
namespace TetrominoDeposition.Ages
namespace Diagram

variable {i J N : ℕ} {δ : ℝ}

lemma gap_index {E : ℕ → ℝ} (f : ℕ → ℕ) (hf : ∀ i n, f i+n ≤ f (i+n))
    (ha : Antitone E) (hn : ∀ n, 0 ≤ E n) (hJ : J+1 ≤ N)
    {m : ℕ} (h₀ : E (f i+1) < m*δ) :
    ∃ j : ℕ, i+N ≤ j ∧ j ≤ i+m*N ∧ J ≤ f j ∧ f i+1 ≤ f j-J ∧
      E (f j-J)-E (f j+1) ≤ δ := by
  let e := fun k => E (f (i+k*N)+1)
  have he : e 0 < m*δ := by simpa only [e,zero_mul,add_zero] using h₀
  obtain ⟨k,hk,hk'⟩ := ratio_plateau_drop e (hn _) he
  let j := i+(k+1)*N
  have hlu : i+N ≤ j := by unfold j; rw [Nat.succ_mul]; omega
  have hlu' : j ≤ i+m*N := Nat.add_le_add_left (Nat.mul_le_mul_right N hk) _
  have h₁ : f i+N ≤ f j := by
    apply le_trans (hf i N)
    have hp := hf (i+N) (j-(i+N))
    rw [Nat.add_sub_of_le hlu] at hp
    omega
  have h₂ : f (i+k*N)+N ≤ f j := by
    unfold j
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact hf _ _
  have hh := ha (show f (i+k*N)+1 ≤ f j-J by omega)
  exact ⟨j,hlu,hlu',by omega,by omega,sub_le_iff_le_add'.mpr (hh.trans hk')⟩

end Diagram

end TetrominoDeposition.Ages
