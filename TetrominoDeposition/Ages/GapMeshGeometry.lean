/-
Le Chen. A finite symmetric range of dyadic mesh cells covers all sites in the window. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapJensenDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

lemma mesh_site {J n : ℕ} {W A : ℝ} (hJ : J ≤ n) (hW : W < 2*(2:ℝ)^n) (hA : 1 ≤ A)
    (i : ℤ) (hi : |(i:ℝ)| ≤ A*W) :
    ∃ q : ℤ, |(q:ℝ)| ≤ 2*A*(2:ℝ)^J+1 ∧
      |(i:ℝ)-((q*2^(n-J):ℤ):ℝ)| ≤ (2:ℝ)^(n-J) := by
  let L := (2:ℝ)^(n-J)
  have hL : 0 < L := by unfold L; positivity
  let q := ⌊(i:ℝ)/L⌋
  have h₁ : (q:ℝ)*L ≤ (i:ℝ) := (le_div_iff₀ hL).mp (Int.floor_le _)
  have h₂ : (i:ℝ) < ((q:ℝ)+1)*L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  have hdr : |(i:ℝ)-(q:ℝ)*L| ≤ L := by
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith only [h₂]
  refine ⟨q,?_,by push_cast; exact hdr⟩
  have ht := abs_sub_le ((q:ℝ)*L) (i:ℝ) 0
  rw [sub_zero,sub_zero,abs_sub_comm _ (i:ℝ),abs_mul,abs_of_pos hL] at ht
  have hR : (2:ℝ)^J * L = 2^n := by unfold L; rw [← pow_add,Nat.add_sub_of_le hJ]
  have hu := mul_le_mul_of_nonneg_left hW.le (zero_le_one.trans hA)
  rw [← hR] at hu
  exact le_of_mul_le_mul_right (by linarith only [ht,hi,hu,hdr]) hL

lemma mesh_size {J n : ℕ} {ρ W : ℝ} (hr : 0 < ρ) (hJ : J ≤ n)
    (hm : 1 ≤ ρ*(2:ℝ)^J) (hW : (2:ℝ)^n ≤ W) :
    (2:ℝ)^(n-J) ≤ ρ*W ∧ (2:ℝ)^(n-J) ≤ W := by
  have he : (2:ℝ)^J * 2^(n-J) = 2^n := by rw [← pow_add,Nat.add_sub_of_le hJ]
  have h₁ := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (2:ℝ)^(n-J))
  rw [one_mul,mul_assoc,he] at h₁
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_left hW hr.le),?_⟩
  exact (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (Nat.sub_le n J)).trans hW

end TetrominoDeposition.Ages.Diagram
