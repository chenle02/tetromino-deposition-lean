/-
Le Chen. B09 interval sub-chain construction inside the outer window, level duration and scale
ratio bounds uniform in D, and uniform bound on the normalized level-error constant CE.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusAbsorb
public import TetrominoDeposition.Cell.PhysicalModulusZTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

lemma div_le_div_of_le_num {x y d : ℝ} (hd : 0 < d) (hxy : x ≤ y) : x / d ≤ y / d := by
  apply (div_le_iff₀ hd).mpr
  rw [div_mul_cancel₀ y (ne_of_gt hd)]
  exact hxy

lemma interval_piece_chain {n : Counts} {b : Marks} {w D a e : Time} {J : ℕ}
    {t₀ : ℝ} {cs : List ℤ} {x y q : ℤ}
    (ht₀ : 0 < t₀) (hLJ : t₀ ≤ (dyLen D J : ℝ))
    (hwa : w ≤ a) (hae : a ≤ e) (hewD : e ≤ w + D)
    (hr : Route n b a y (Ioc a e) cs x q) :
    ∃ ps : List PieceData, PieceChain n b ps a x e y q ∧
      (∀ p ∈ ps, PartSpec w D J p) ∧
      (∀ j : ℕ, (ps.countP (fun p => decide (p.j = j))) ≤ 4) ∧
      (ps.countP (fun p => p.isPart)) ≤ 2 ∧
      (∀ p ∈ ps, a ≤ p.u ∧ p.v ≤ e) := by
  obtain ⟨tL, tR, mid, hspec, hLt, hRt, hmidf, hcount, hcov⟩ :=
    exists_part_templates (w := w) (D := D) ht₀ hLJ hwa hae hewD
  obtain ⟨ps, hchain, hmap⟩ :=
    build_pieceChain (tL :: (mid ++ [tR])) hr hcov (fun p hp => (hspec p hp).uv_le)
  have hps : ∀ p ∈ ps, PartSpec w D J p :=
    fun p hp => chain_spec_of_map hmap hspec hp
  have huv : ∀ p ∈ ps, p.u ≤ p.v := fun p hp => (hps p hp).uv_le
  exact ⟨ps, hchain, hps, chain_counts_j_le_four hmap hcount,
    chain_counts_part_le_two hmap hLt hRt hmidf,
    pieceChain_time_bounds hchain huv⟩

lemma part_L_real_nonneg (D : Time) (j : ℕ) : 0 ≤ (dyLen D j : ℝ) :=
  NNReal.coe_nonneg _

def cLConst (t₀ : ℝ) : ℝ := max (2 * t₀) 1

lemma cLConst_pos {t₀ : ℝ} (_ht₀ : 0 < t₀) : 0 < cLConst t₀ := by
  unfold cLConst
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)

lemma cLConst_ge_one {t₀ : ℝ} (_ht₀ : 0 < t₀) : 1 ≤ cLConst t₀ :=
  le_max_right _ _

lemma cLConst_two_t₀_le {t₀ : ℝ} (_ht₀ : 0 < t₀) : 2 * t₀ ≤ cLConst t₀ :=
  le_max_left _ _

lemma part_rpow_ratio_le {w D u0 v0 : Time} {J : ℕ} {p : PieceData} {a t₀ : ℝ}
    (hp : PartSpec w D J p) (hu : u0 ≤ p.u) (hv : p.v ≤ v0)
    (hD_pos : 0 < (D : ℝ)) (ht₀ : 0 < t₀) (ha : 0 < a)
    (hLJ_hi : (dyLen D J : ℝ) ≤ 2 * t₀) :
    ((dyLen D p.j : ℝ) / (D : ℝ)) ^ a ≤
      (cLConst t₀) ^ a *
        (((((v0 : ℝ) - (u0 : ℝ)) + 1) / (D : ℝ)) ^ a) := by
  have hL0 := part_L_real_nonneg D p.j
  have huR : (u0 : ℝ) ≤ (p.u : ℝ) := by exact_mod_cast hu
  have hvR : (p.v : ℝ) ≤ (v0 : ℝ) := by exact_mod_cast hv
  have huvR : (p.u : ℝ) ≤ (p.v : ℝ) := by exact_mod_cast hp.uv_le
  have hRpos : 0 <
      (((v0 : ℝ) - (u0 : ℝ) + 1) / (D : ℝ)) ^ a :=
    Real.rpow_pos_of_pos (div_pos (by linarith) hD_pos) a
  have hC1 : (1 : ℝ) ≤ (cLConst t₀) ^ a := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (cLConst_ge_one ht₀) ha.le
    rw [Real.one_rpow] at h
    exact h
  by_cases hb : p.isPart = true
  · obtain ⟨hpjJ, _⟩ := hp.part_bound hb
    have hL_eq : (dyLen D p.j : ℝ) = (dyLen D J : ℝ) := by rw [hpjJ]
    have hL_le : (dyLen D p.j : ℝ) ≤ 2 * t₀ := by rw [hL_eq]; exact hLJ_hi
    have hbase_le : (dyLen D p.j : ℝ) / (D : ℝ) ≤ (2 * t₀) / (D : ℝ) :=
      div_le_div_of_le_num hD_pos hL_le
    have hr1 := Real.rpow_le_rpow (div_nonneg hL0 hD_pos.le) hbase_le ha.le
    have hCL0 : 0 ≤ cLConst t₀ := (cLConst_pos ht₀).le
    have hstep : cLConst t₀ ≤
        cLConst t₀ * (((v0 : ℝ) - (u0 : ℝ)) + 1) := by
      have h := mul_le_mul_of_nonneg_left
        (show (1 : ℝ) ≤ ((v0 : ℝ) - (u0 : ℝ)) + 1 by linarith) hCL0
      simpa only [mul_one] using h
    have h2t_le : 2 * t₀ ≤ cLConst t₀ * (((v0 : ℝ) - (u0 : ℝ)) + 1) :=
      le_trans (cLConst_two_t₀_le ht₀) hstep
    have hdiv_le := div_le_div_of_le_num hD_pos h2t_le
    have heq : (cLConst t₀ * (((v0 : ℝ) - (u0 : ℝ)) + 1)) / (D : ℝ) =
        cLConst t₀ * (((v0 : ℝ) - (u0 : ℝ) + 1) / (D : ℝ)) :=
      mul_div_assoc _ _ _
    rw [heq] at hdiv_le
    have hr2 := Real.rpow_le_rpow
      (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * t₀) hD_pos.le) hdiv_le ha.le
    rw [Real.mul_rpow hCL0 (div_nonneg (by linarith : (0 : ℝ) ≤ (v0 : ℝ) - (u0 : ℝ) + 1) hD_pos.le)] at hr2
    linarith
  · have hb' : p.isPart = false := by
      cases hpv : p.isPart with
      | false => rfl
      | true => exact absurd hpv hb
    obtain ⟨m, _hm, hUm, hVm⟩ := hp.cell
    obtain ⟨huU, hvV⟩ := hp.full_eq hb'
    have hL_eq : (dyLen D p.j : ℝ) = (p.v : ℝ) - (p.u : ℝ) := by
      rw [huU, hvV, hUm, hVm]
      exact (gEnd_gStart_sub_real w D p.j m).symm
    have hL_le : (dyLen D p.j : ℝ) ≤ (v0 : ℝ) - (u0 : ℝ) := by
      rw [hL_eq]
      linarith
    have hbase_le : (dyLen D p.j : ℝ) / (D : ℝ) ≤
        ((v0 : ℝ) - (u0 : ℝ) + 1) / (D : ℝ) :=
      div_le_div_of_le_num hD_pos (by linarith)
    have hr1 := Real.rpow_le_rpow (div_nonneg hL0 hD_pos.le) hbase_le ha.le
    have hmul := mul_le_mul_of_nonneg_right hC1 hRpos.le
    rw [one_mul] at hmul
    linarith

lemma part_BL_bound {D : Time} {J : ℕ} {p : PieceData}
    {B : ℝ → ℝ} {c_low a_low a t₀_low t₀ : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hD_pos : 0 < (D : ℝ))
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low)
    (ht0_low : t₀_low ≤ t₀) (htLJ : t₀ ≤ (dyLen D J : ℝ))
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t → c_low * (t / s) ^ a_low ≤ B t / B s)
    (hpj : p.j ≤ J) {Ra CLa : ℝ} (hrpow :
      ((dyLen D p.j : ℝ) / (D : ℝ)) ^ a ≤ CLa * Ra) :
    B (dyLen D p.j : ℝ) ≤ (1 / c_low) * CLa * Ra * B (D : ℝ) := by
  have hBDpos : 0 < B (D : ℝ) := hpos _ hD_pos
  have hLk_pos : 0 < (dyLen D p.j : ℝ) := by
    rw [dyLen_coe]
    exact div_pos hD_pos (pow_pos (by norm_num : (0 : ℝ) < 2) p.j)
  have hLk_le_D : (dyLen D p.j : ℝ) ≤ (D : ℝ) := dyLen_le_D_real hD_pos
  have hLk_ge_low : t₀_low ≤ (dyLen D p.j : ℝ) :=
    le_trans ht0_low (le_trans htLJ (dyLen_level_ge hD_pos hpj))
  have hLowk := hLow _ _ hLk_ge_low hLk_le_D
  have hs_div_le1 : (dyLen D p.j : ℝ) / (D : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hD_pos).mpr
    linarith
  have hratio := b_ratio_lower_le (c₀ := c_low) (a₀ := a_low) (a := a)
    hpos hc_low ha haa hLk_pos hLk_le_D hs_div_le1 hLowk
  have hBL0 : B (dyLen D p.j : ℝ) ≤
      ((1 / c_low) * ((dyLen D p.j : ℝ) / (D : ℝ)) ^ a) * B (D : ℝ) :=
    (div_le_iff₀ hBDpos).mp hratio
  have hc1 : 0 ≤ (1 : ℝ) / c_low := div_nonneg (by norm_num) hc_low.le
  have hmul := mul_le_mul_of_nonneg_left hrpow (mul_nonneg hc1 hBDpos.le)
  linarith

def gSPart (a : ℝ) : ℝ := gSum0 (qScale a) + gSum1 (qScale a) + 1

lemma gSPart_pos {a : ℝ} (ha : 0 < a) : 0 < gSPart a := by
  unfold gSPart
  have h0 : 0 < gSum0 (qScale a) := gSum0_pos (qScale_lt_one ha)
  have h1 : 0 ≤ gSum1 (qScale a) := gSum1_nonneg (qScale_pos ha)
  linarith

def ceUniBound (C₀ c_low t₀ v0 a : ℝ) (B : ℝ → ℝ) : ℝ :=
  4 * C₀ * (1 / c_low) * gSPart a + (2 * ((2 * t₀) * |v0|) + 1) / B t₀

lemma ceUniBound_pos {C₀ c_low t₀ v0 a : ℝ} {B : ℝ → ℝ}
    (hC₀ : 0 < C₀) (hc_low : 0 < c_low) (ha : 0 < a) (ht₀ : 0 < t₀)
    (hBt : 0 < B t₀) : 0 < ceUniBound C₀ c_low t₀ v0 a B := by
  unfold ceUniBound
  have h1 : 0 < 4 * C₀ * (1 / c_low) * gSPart a := by
    apply mul_pos (mul_pos (mul_pos (by norm_num) hC₀)
      (div_pos (by norm_num) hc_low)) (gSPart_pos ha)
  have hnum : 0 < 2 * ((2 * t₀) * |v0|) + 1 := by
    have habs := abs_nonneg v0
    have hmul := mul_nonneg ht₀.le habs
    linarith
  have h2 : 0 < (2 * ((2 * t₀) * |v0|) + 1) / B t₀ := div_pos hnum hBt
  linarith

lemma errCE_div_le {B : ℝ → ℝ} {D : Time} {C₀ c_low a t₀ v0 : ℝ} {J : ℕ}
    (hBD : 0 < B (D : ℝ)) (hBt : 0 < B t₀) (hBtBD : B t₀ ≤ B (D : ℝ))
    (_hC₀ : 0 < C₀) (_hc_low : 0 < c_low) (_ha : 0 < a) (_ht₀ : 0 < t₀)
    (hLJhi : (dyLen D J : ℝ) ≤ 2 * t₀) :
    errLevelConst 4 C₀ (kBScale B D c_low) a ((dyLen D J : ℝ) * |v0|) /
      B (D : ℝ) ≤ ceUniBound C₀ c_low t₀ v0 a B := by
  have hLJ0 := part_L_real_nonneg D J
  have hK2 : 0 ≤ 2 * ((dyLen D J : ℝ) * |v0|) + 1 := by
    have := mul_nonneg hLJ0 (abs_nonneg v0)
    linarith
  have hCE_eq : errLevelConst 4 C₀ (kBScale B D c_low) a
      ((dyLen D J : ℝ) * |v0|) =
      (4 * C₀ * (1 / c_low) * gSPart a) * B (D : ℝ) +
        (2 * ((dyLen D J : ℝ) * |v0|) + 1) := by
    unfold errLevelConst kBScale gSPart
    ring
  have hLJle : (dyLen D J : ℝ) * |v0| ≤ (2 * t₀) * |v0| :=
    mul_le_mul_of_nonneg_right hLJhi (abs_nonneg v0)
  have hK2le : 2 * ((dyLen D J : ℝ) * |v0|) + 1 ≤ 2 * ((2 * t₀) * |v0|) + 1 := by
    linarith
  have hdivle : (2 * ((dyLen D J : ℝ) * |v0|) + 1) / B t₀ ≤
      (2 * ((2 * t₀) * |v0|) + 1) / B t₀ := by
    apply (div_le_div_iff₀ hBt hBt).mpr
    exact mul_le_mul_of_nonneg_right hK2le hBt.le
  rw [hCE_eq]
  have hlin := lin_frac_div_le (C1 := 4 * C₀ * (1 / c_low) * gSPart a) hBD hBt hBtBD hK2
  unfold ceUniBound
  linarith

end PhysicalModulus

end TetrominoDeposition.Cell
