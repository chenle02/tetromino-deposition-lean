/-
Le Chen. The finite panel tests within a spatial box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.GridCover
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

variable {m j : ℕ} {i : ℕ × ℤ} {u t W D z R x y K : ℝ}

def trials (m : ℕ) (R W : ℝ) : Finset (ℕ × ℤ) :=
  (Finset.range m) ×ˢ (grid (5*R/(2*W)))

lemma trials_card (m : ℕ) (hW : 0 < W) (hR : 2*W ≤ R) :
    ((trials m R W).card : ℝ) ≤ 8*m*R/W := by
  have h : 1 ≤ 5*R/(2*W) := (le_div_iff₀ (by linarith : 0 < 2*W)).mpr (by linarith)
  have h' : ((grid (5*R/(2*W))).card : ℝ) * W ≤ 8*R := by
    have hg := grid_card h
    rw [← mul_div_assoc] at hg
    have := (le_div_iff₀ (by linarith : 0 < 2*W)).mp hg
    linarith
  rw [trials,Finset.card_product,Finset.card_range,Nat.cast_mul,le_div_iff₀ hW]
  linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) m)]

def trialRegion (u t W D z : ℝ) (i : ℕ × ℤ) : Region :=
  ⟨u+i.1*t,u+i.1*t+t,siteWindow (z+i.2*W) (D*W)⟩

lemma trial_inside (hW : 0 < W) (ht : 0 < t) (hd : 2*D*W ≤ R) (hi : i ∈ trials m R W) :
    Icc (trialRegion u t W D z i).lo (trialRegion u t W D z i).hi ⊆ Icc u (u+m*t) ∧
    (trialRegion u t W D z i).sites ⊆ siteWindow z (3*R) := by
  obtain ⟨hi,hk⟩ := Finset.mem_product.mp hi
  have hj : i.1+1 ≤ m := Finset.mem_range.mp hi
  have hj' : (i.1:ℝ)+1 ≤ m := by exact_mod_cast hj
  have h := (le_div_iff₀ (by linarith : 0 < 2*W)).mp (grid_mem.mp hk)
  constructor
  · apply Icc_subset_Icc
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht.le)
    · change u+i.1*t+t ≤ u+m*t
      linarith only [mul_le_mul_of_nonneg_right hj' ht.le]
  · intro k hmem
    change |(k:ℝ)-(z+i.2*W)| ≤ D*W at hmem
    change |(k:ℝ)-z| ≤ 3*R
    rw [abs_le] at hmem ⊢
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (i.2:ℝ)) hW.le
    have h₂ := mul_le_mul_of_nonneg_right (neg_le_abs (i.2:ℝ)) hW.le
    constructor <;> linarith only [hd,h,h₁,h₂,hmem.1,hmem.2]

lemma trials_cover (hW : 0 < W) (hR : 2*W ≤ R) (hj : j < m) (hx : |x-z| ≤ 2*R)
    (hy : |y-x| ≤ K*W) :
    ∃ k : ℤ, (j,k) ∈ trials m R W ∧ |x-(z+k*W)| ≤ (K+4)*W ∧ |y-(z+k*W)| ≤ (K+4)*W := by
  have h : 2*R ≤ (5*R/(2*W)-1)*W := by
    have he := div_mul_cancel₀ (5*R) (by linarith : 2*W ≠ 0)
    linarith
  obtain ⟨hk,hd⟩ := grid_cover hW (hx.trans h)
  refine ⟨⌊(x-z)/W⌋,Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj,hk⟩,?_⟩
  rw [abs_le] at hd hy
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end TetrominoDeposition.Shells.Diameter
