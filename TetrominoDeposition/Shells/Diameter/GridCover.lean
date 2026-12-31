/-
Le Chen. Spacing, coverage and local multiplicity of an integer grid. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Regions
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

variable {x W B R : ℝ}

def grid (x : ℝ) : Finset ℤ := Finset.Icc (-⌊x⌋) ⌊x⌋

lemma grid_mem {k : ℤ} : k ∈ grid B ↔ |(k:ℝ)| ≤ B := by
  rw [grid,Finset.mem_Icc,abs_le]
  have h : -⌊B⌋ ≤ k ↔ -k ≤ ⌊B⌋ := by omega
  rw [h,Int.le_floor,Int.le_floor,Int.cast_neg,neg_le]

lemma grid_card (hx : 1 ≤ x) : ((grid x).card : ℝ) ≤ 3*x := by
  have hf : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr (by linarith)
  have hc : ((grid x).card : ℤ) = ⌊x⌋ + 1 - -⌊x⌋ :=
    Int.card_Icc_of_le (-⌊x⌋) ⌊x⌋ (by omega)
  have hc' : ((grid x).card : ℝ) = (⌊x⌋:ℝ) + 1 - -(⌊x⌋:ℝ) := by exact_mod_cast hc
  linarith only [hc',Int.floor_le x,hx]

lemma grid_cover (hW : 0 < W) (hx : |x| ≤ (B-1)*W) :
    ⌊x/W⌋ ∈ grid B ∧ |x - (⌊x/W⌋:ℝ)*W| ≤ W := by
  have hf := (le_div_iff₀ hW).mp (Int.floor_le (x/W))
  have hf' := (div_lt_iff₀ hW).mp (Int.lt_floor_add_one (x/W))
  rcases abs_le.mp hx with ⟨hl,hr⟩
  rw [grid_mem,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨by linarith,by linarith⟩⟩
  · exact le_of_mul_le_mul_right (by linarith) hW
  · exact le_of_mul_le_mul_right (by linarith) hW

lemma grid_near (I : Finset ℤ) (x : ℝ) (hR : 0 < R) :
    (I.filter (fun i : ℤ => |x - i*R| ≤ 4*R)).card ≤ 10 := by
  refine (Finset.card_le_card (t := Finset.Icc (⌊x/R⌋-4) (⌊x/R⌋+5)) ?_).trans ?_
  · intro k hk
    obtain ⟨hl,hr⟩ := abs_le.mp (Finset.mem_filter.mp hk).2
    have ha := (le_div_iff₀ hR).mp (Int.floor_le (x/R))
    have hb := (div_lt_iff₀ hR).mp (Int.lt_floor_add_one (x/R))
    rw [Finset.mem_Icc]
    have hi : (⌊x/R⌋:ℝ)-4 ≤ k := le_of_mul_le_mul_right (by linarith) hR
    have hj : (k:ℝ) ≤ (⌊x/R⌋:ℝ)+5 := le_of_mul_le_mul_right (by linarith) hR
    exact ⟨by exact_mod_cast hi,by exact_mod_cast hj⟩
  · rw [Int.card_Icc]
    omega

end TetrominoDeposition.Shells.Diameter
