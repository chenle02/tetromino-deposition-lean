/-
Le Chen. B09 geometric weighted sums and generic list level-sum bounds with per-level count
bounds. Pure numeric/list lemmas for path error sums.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusEst
public import TetrominoDeposition.Cell.PhysicalModulusGrid
public import TetrominoDeposition.Cell.PhysicalModulusTestSets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

namespace PhysicalModulus

def qScale (a : ℝ) : ℝ := ((2 : ℝ) ^ a)⁻¹

lemma qScale_pos {a : ℝ} (_ha : 0 < a) : 0 < qScale a := by
  unfold qScale
  exact inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) a)

lemma qScale_lt_one {a : ℝ} (ha : 0 < a) : qScale a < 1 := by
  unfold qScale
  exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) a)).mpr
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) ha)

def gSum0 (q2 : ℝ) : ℝ := (1 - q2)⁻¹

def gSum1 (q2 : ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) * q2 ^ j

lemma gSum0_pos {q2 : ℝ} (hq21 : q2 < 1) : 0 < gSum0 q2 :=
  inv_pos.mpr (sub_pos.mpr hq21)

lemma gSum1_nonneg {q2 : ℝ} (hq2 : 0 < q2) : 0 ≤ gSum1 q2 := by
  unfold gSum1
  exact tsum_nonneg (fun j => mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hq2.le j))

lemma level_geom_sum_le {q2 A L : ℝ} (hq2 : 0 < q2) (hq21 : q2 < 1)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), (A + (j : ℝ) + L) * q2 ^ j) ≤
      (gSum0 q2 + gSum1 q2 + 1) * (A + L + 1) := by
  have hS0 : 0 ≤ gSum0 q2 := (gSum0_pos hq21).le
  have hS1 : 0 ≤ gSum1 q2 := gSum1_nonneg hq2
  have hgeom0 : (∑ j ∈ Finset.range (J + 1), q2 ^ j) ≤ gSum0 q2 :=
    geom_partial_le hq2 hq21 J
  have hgeom1 : (∑ j ∈ Finset.range (J + 1), (j : ℝ) * q2 ^ j) ≤ gSum1 q2 :=
    lin_geom_partial_le hq2 (by rw [Real.norm_of_nonneg hq2.le]; exact hq21) J
  have hsplit : ∀ j : ℕ, (A + (j : ℝ) + L) * q2 ^ j =
      (A + L) * q2 ^ j + (j : ℝ) * q2 ^ j := by
    intro j
    ring
  have hsum_eq : (∑ j ∈ Finset.range (J + 1), (A + (j : ℝ) + L) * q2 ^ j) =
      (A + L) * (∑ j ∈ Finset.range (J + 1), q2 ^ j) +
        (∑ j ∈ Finset.range (J + 1), (j : ℝ) * q2 ^ j) := by
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hAL0 : 0 ≤ A + L := by linarith
  have hmulA := mul_le_mul_of_nonneg_left hgeom0 hAL0
  have hfin : (A + L) * gSum0 q2 + gSum1 q2 ≤
      (gSum0 q2 + gSum1 q2 + 1) * (A + L + 1) := by
    have hp1 := mul_nonneg hS1 hA
    have hp2 := mul_nonneg hS1 hL
    linarith
  rw [hsum_eq]
  linarith

/-- Pointwise per-piece bound E p <= h (p.j) with level counts <= Ccnt gives
total list sum bounded by Ccnt times level sum. -/
lemma list_sum_le_count_mul_level (L : List PieceData) (g : PieceData → ℝ)
    (h : ℕ → ℝ) (J : ℕ) (Ccnt : ℕ)
    (hlvl : ∀ p ∈ L, p.j ≤ J) (hh : ∀ j : ℕ, 0 ≤ h j)
    (hcount : ∀ j : ℕ, (L.countP (fun p => decide (p.j = j))) ≤ Ccnt)
    (hg : ∀ p ∈ L, g p ≤ h p.j) :
    ((L.map g).sum) ≤ (Ccnt : ℝ) * (∑ k ∈ Finset.range (J + 1), h k) := by
  have hbase := list_sum_le_level_count L (fun p => p.j) g h (J + 1)
    (fun p hp => by have := hlvl p hp; omega) hg
  refine le_trans hbase ?_
  calc (∑ k ∈ Finset.range (J + 1),
        ((L.countP (fun p => decide (p.j = k)) : ℕ) : ℝ) * h k)
      ≤ ∑ k ∈ Finset.range (J + 1), (Ccnt : ℝ) * h k := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_right _ (hh k)
        have hc := hcount k
        exact_mod_cast hc
    _ = (Ccnt : ℝ) * (∑ k ∈ Finset.range (J + 1), h k) := by
        rw [Finset.mul_sum]

/-- Bin cover: every real Y has a bin index (b, n) with z_c <= Y < z_c + W_L,
where z_c = z + (binK b n)*W_L. -/
lemma exists_bin_cover (z Y W_L : ℝ) (hW : 0 < W_L) :
    ∃ b : Bool, ∃ n : ℕ,
      z + ((binK b n : ℤ) : ℝ) * W_L ≤ Y ∧
      Y < z + ((binK b n : ℤ) : ℝ) * W_L + W_L := by
  obtain ⟨mB, hmB_def⟩ : ∃ m : ℤ, m = ⌊(Y - z) / W_L⌋ := ⟨_, rfl⟩
  have hf1 : ((mB : ℤ) : ℝ) ≤ (Y - z) / W_L := by
    rw [hmB_def]
    exact Int.floor_le _
  have hf2 : (Y - z) / W_L < ((mB : ℤ) : ℝ) + 1 := by
    rw [hmB_def]
    exact Int.lt_floor_add_one _
  have hmul1 := mul_le_mul_of_nonneg_right hf1 hW.le
  have hmul2 := mul_lt_mul_of_pos_right hf2 hW
  rw [div_mul_cancel₀ (Y - z) (ne_of_gt hW)] at hmul1
  rw [add_mul, one_mul, div_mul_cancel₀ (Y - z) (ne_of_gt hW)] at hmul2
  by_cases hmB0 : 0 ≤ mB
  · refine ⟨true, mB.toNat, ?_, ?_⟩
    · have hkc : ((binK true mB.toNat : ℤ) : ℝ) = ((mB : ℤ) : ℝ) := by
        have hk : binK true mB.toNat = mB := by
          change ((mB.toNat : ℕ) : ℤ) = mB
          omega
        rw [hk]
      rw [hkc]
      linarith
    · have hkc : ((binK true mB.toNat : ℤ) : ℝ) = ((mB : ℤ) : ℝ) := by
        have hk : binK true mB.toNat = mB := by
          change ((mB.toNat : ℕ) : ℤ) = mB
          omega
        rw [hk]
      rw [hkc]
      linarith
  · have hmBlt : mB < 0 := by omega
    refine ⟨false, (-mB - 1).toNat, ?_, ?_⟩
    · have hkc : ((binK false (-mB - 1).toNat : ℤ) : ℝ) = ((mB : ℤ) : ℝ) := by
        have hk : binK false (-mB - 1).toNat = mB := by
          simp only [binK, Bool.false_eq_true, ite_false]
          omega
        rw [hk]
      rw [hkc]
      linarith
    · have hkc : ((binK false (-mB - 1).toNat : ℤ) : ℝ) = ((mB : ℤ) : ℝ) := by
        have hk : binK false (-mB - 1).toNat = mB := by
          simp only [binK, Bool.false_eq_true, ite_false]
          omega
        rw [hk]
      rw [hkc]
      linarith

end PhysicalModulus

end TetrominoDeposition.Cell
