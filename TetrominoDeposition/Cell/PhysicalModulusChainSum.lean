/-
Le Chen. B09 summed piece bounds on a PieceChain: extraction of PartSpec, level and partial
counts from template map equality, and bound of the summed piece error by errLevelConst times
(A + Llog + 1) plus displacement-sum lower relation.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusPathSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

lemma chain_spec_of_map {ps tmpls : List PieceData} {w D : Time} {J : ℕ}
    (hmap : List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) ps =
      List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) tmpls)
    (hspec : ∀ t ∈ tmpls, PartSpec w D J t) {p : PieceData} (hp : p ∈ ps) :
    PartSpec w D J p := by
  obtain ⟨t, ht, heq⟩ := piece_map_correspond hmap hp
  exact partSpec_of_tuple_eq (hspec t ht) heq

lemma chain_counts_j_le_four {ps mid : List PieceData} {tL tR : PieceData}
    (hmap : List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) ps =
      List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) (tL :: (mid ++ [tR])))
    (hcount : ∀ j : ℕ, (mid.countP (fun t => decide (t.j = j))) ≤ 2)
    (j : ℕ) : (ps.countP (fun p => decide (p.j = j))) ≤ 4 := by
  rw [countP_j_eq_of_map hmap j]
  exact countP_j_tmpls_le_four hcount j

lemma chain_counts_part_le_two {ps mid : List PieceData} {tL tR : PieceData}
    (hmap : List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) ps =
      List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) (tL :: (mid ++ [tR])))
    (hL : tL.isPart = true) (hR : tR.isPart = true)
    (hmid : ∀ t ∈ mid, t.isPart = false) :
    (ps.countP (fun p => p.isPart)) ≤ 2 := by
  rw [countP_isPart_eq_of_map hmap]
  exact countP_isPart_tmpls_le_two hL hR hmid

def pieceDispVal (p : PieceData) : ℝ := |(p.xin : ℝ) - (p.yout : ℝ)|

def pieceDfun (B : ℝ → ℝ) (D : Time) (p : PieceData) : ℝ :=
  pieceDispVal p / (2 * B (dyLen D p.j : ℝ))

def chainBin {B : ℝ → ℝ} (D : Time) (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hD_pos : 0 < (D : ℝ)) (z : ℝ) (p : PieceData) : Bool × ℕ :=
  binPairOf z (p.yout : ℝ) B D p.j (cellW_pos_all hpos D hD_pos p.j)

lemma chainBin_spec {B : ℝ → ℝ} (D : Time) (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hD_pos : 0 < (D : ℝ)) (z : ℝ) (p : PieceData) :
    z + (binK (chainBin D hpos hD_pos z p).1 (chainBin D hpos hD_pos z p).2 : ℝ) *
        cellW B D p.j ≤ (p.yout : ℝ) ∧
      (p.yout : ℝ) < z + (binK (chainBin D hpos hD_pos z p).1
        (chainBin D hpos hD_pos z p).2 : ℝ) * cellW B D p.j + cellW B D p.j := by
  unfold chainBin
  exact binPairOf_spec z (p.yout : ℝ) B D p.j (cellW_pos_all hpos D hD_pos p.j)

def chainPen {B : ℝ → ℝ} (D : Time) (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hD_pos : 0 < (D : ℝ)) (C₀ : ℝ) (k : ℕ) (z : ℝ) (p : PieceData) : ℝ :=
  penAt C₀ ((k + 1 : ℕ) : ℝ) B D p.j
    (chainBin D hpos hD_pos z p).1 (chainBin D hpos hD_pos z p).2

def chainEraw (B : ℝ → ℝ) (D : Time) (Kextra : ℝ) (C₀ : ℝ) (k : ℕ) (z : ℝ)
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hD_pos : 0 < (D : ℝ))
    (p : PieceData) : ℝ :=
  chainPen D hpos hD_pos C₀ k z p * B (dyLen D p.j : ℝ) +
    (if p.isPart then Kextra else 0)

def kBScale (B : ℝ → ℝ) (D : Time) (c_low : ℝ) : ℝ :=
  B (D : ℝ) * (1 / c_low)

lemma kBScale_pos {B : ℝ → ℝ} {D : Time} {c_low : ℝ}
    (hBD : 0 < B (D : ℝ)) (hc_low : 0 < c_low) :
    0 < kBScale B D c_low := by
  unfold kBScale
  exact mul_pos hBD (one_div_pos.mpr hc_low)

lemma inv_two_pow_rpow_eq (a : ℝ) (k : ℕ) :
    (((2 : ℝ) ^ k)⁻¹) ^ a = (qScale a) ^ k := by
  calc (((2 : ℝ) ^ k)⁻¹) ^ a = (((2 : ℝ) ^ k) ^ a)⁻¹ :=
      Real.inv_rpow (by positivity) a
    _ = (((2 : ℝ) ^ a) ^ k)⁻¹ := by
        rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) a k]
    _ = (qScale a) ^ k := by
        unfold qScale
        exact (inv_pow ((2 : ℝ) ^ a) k).symm

lemma chain_sum_bounds {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    {v0 t₀ : ℝ} {B : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (k : ℕ) (z : ℝ) (J : ℕ)
    (hgood : modSlab n b w (w + D) ∈ goodLevelSet C₀ v0 B z D J (k + 1))
    (ht₀ : 0 < t₀) (htLJ : t₀ ≤ (dyLen D J : ℝ)) (hD_pos : 0 < (D : ℝ))
    {c_low a_low a : ℝ}
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low)
    {t₀_low : ℝ} (ht0_low : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    (ps : List PieceData) {s0 t0 : Time} {x y q : ℤ}
    (hchain : PieceChain n b ps s0 x t0 y q)
    (hps : ∀ p ∈ ps, PartSpec w D J p)
    (hcount_j : ∀ j, (ps.countP (fun p => decide (p.j = j))) ≤ 4)
    (hcount_part : (ps.countP (fun p => p.isPart)) ≤ 2)
    (R_y Llog : ℝ) (hR_y : ∀ p ∈ ps, |(p.yout : ℝ) - z| ≤ R_y)
    (hRy0 : 0 ≤ R_y) (hLlog_def : Llog = Real.log (3 + R_y / modW B D)) :
    (((q : ℝ) - ((t0 : ℝ) - (s0 : ℝ)) * v0 +
        (ps.map (pieceDfun B D)).sum) ≤
      errLevelConst 4 C₀ (kBScale B D c_low) a
        ((dyLen D J : ℝ) * |v0|) * (((k + 1 : ℕ) : ℝ) + Llog + 1)) ∧
    ((ps.map pieceDispVal).sum / (2 * B (D : ℝ)) ≤
      (ps.map (pieceDfun B D)).sum) := by
  have hWpos : 0 < modW B D := modW_pos hpos D hD_pos
  have hLlog0 : 0 ≤ Llog := by
    rw [hLlog_def]
    apply Real.log_nonneg
    have hdiv0 : 0 ≤ R_y / modW B D := div_nonneg hRy0 hWpos.le
    linarith
  have hKextra0 : 0 ≤ (dyLen D J : ℝ) * |v0| :=
    mul_nonneg (le_of_lt (lt_of_lt_of_le ht₀ htLJ)) (abs_nonneg v0)
  have hLk_all_pos : ∀ k : ℕ, 0 < (dyLen D k : ℝ) := by
    intro k
    rw [dyLen_coe]
    exact div_pos hD_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k)
  have hLk_le_D_all : ∀ k : ℕ, (dyLen D k : ℝ) ≤ (D : ℝ) :=
    fun k => dyLen_le_D_real hD_pos
  have hBL0 : ∀ k : ℕ, 0 ≤ B (dyLen D k : ℝ) :=
    fun k => (hpos _ (hLk_all_pos k)).le
  have hKb0 : 0 ≤ kBScale B D c_low :=
    (kBScale_pos (hpos _ hD_pos) hc_low).le
  have hBL : ∀ k : ℕ, k ≤ J →
      B (dyLen D k : ℝ) ≤ kBScale B D c_low * (qScale a) ^ k := by
    intro k hk
    have hLk_pos := hLk_all_pos k
    have hLk_le_D := hLk_le_D_all k
    have hLk_ge_low : t₀_low ≤ (dyLen D k : ℝ) :=
      le_trans ht0_low (le_trans htLJ (dyLen_level_ge hD_pos hk))
    have hLowk := hLow (dyLen D k : ℝ) (D : ℝ) hLk_ge_low hLk_le_D
    have hs_div_le1 : (dyLen D k : ℝ) / (D : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hD_pos).mpr
      linarith
    have hratio := b_ratio_lower_le (c₀ := c_low) (a₀ := a_low) (a := a)
      hpos hc_low ha haa hLk_pos hLk_le_D hs_div_le1 hLowk
    have hLdiv : (dyLen D k : ℝ) / (D : ℝ) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [dyLen_coe]
      field_simp [ne_of_gt hD_pos]
    rw [hLdiv, inv_two_pow_rpow_eq] at hratio
    have hBDpos : 0 < B (D : ℝ) := hpos _ hD_pos
    have hmul := mul_le_mul_of_nonneg_right hratio hBDpos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hBDpos)] at hmul
    unfold kBScale
    linarith
  have hdE : ∀ p ∈ ps, (p.d : ℝ) - ((p.v : ℝ) - (p.u : ℝ)) * v0 +
      pieceDfun B D p ≤
      chainEraw B D ((dyLen D J : ℝ) * |v0|) C₀ k z hpos hD_pos p := by
    intro p hp
    have hgb := piece_good_bound_for hn b w D hpos hmono C₀ hC₀ k z J p hgood
      ht₀ htLJ hD_pos (hps p hp) (pieceChain_mem_route hchain hp) R_y hRy0
      (hR_y p hp) (chainBin D hpos hD_pos z p).1 (chainBin D hpos hD_pos z p).2
      (chainBin_spec D hpos hD_pos z p).1 (chainBin_spec D hpos hD_pos z p).2
    have hextra_eq : (if p.isPart then (dyLen D p.j : ℝ) * |v0| else 0) =
        (if p.isPart then (dyLen D J : ℝ) * |v0| else 0) := by
      by_cases hp_bool : p.isPart = true
      · obtain ⟨hpj, _⟩ := (hps p hp).part_bound hp_bool
        rw [hpj]
      · simp [hp_bool]
    rw [hextra_eq] at hgb
    simpa only [chainEraw, chainPen, pieceDfun, pieceDispVal] using hgb.1
  have hE_le : ∀ p ∈ ps, chainEraw B D ((dyLen D J : ℝ) * |v0|) C₀ k z hpos hD_pos p ≤
      penMaxLevel C₀ ((k + 1 : ℕ) : ℝ) Llog p.j *
        B (dyLen D p.j : ℝ) + (if p.isPart then (dyLen D J : ℝ) * |v0| else 0) := by
    intro p hp
    have hgb := piece_good_bound_for hn b w D hpos hmono C₀ hC₀ k z J p hgood
      ht₀ htLJ hD_pos (hps p hp) (pieceChain_mem_route hchain hp) R_y hRy0
      (hR_y p hp) (chainBin D hpos hD_pos z p).1 (chainBin D hpos hD_pos z p).2
      (chainBin_spec D hpos hD_pos z p).1 (chainBin_spec D hpos hD_pos z p).2
    rw [← hLlog_def] at hgb
    have hBpos_L := hpos _ (hLk_all_pos p.j)
    have hmul := mul_le_mul_of_nonneg_right hgb.2 hBpos_L.le
    simp only [chainEraw, chainPen]
    exact add_le_add hmul le_rfl
  have hsum_raw := pieceChain_sum_ineq hchain v0 (pieceDfun B D)
    (chainEraw B D ((dyLen D J : ℝ) * |v0|) C₀ k z hpos hD_pos) hdE
  have hsum_err := chain_E_sum_le ps
    (chainEraw B D ((dyLen D J : ℝ) * |v0|) C₀ k z hpos hD_pos)
    (fun k => B (dyLen D k : ℝ)) J 4 C₀ ((k + 1 : ℕ) : ℝ) Llog
    ((dyLen D J : ℝ) * |v0|) (kBScale B D c_low) a
    hC₀ (Nat.cast_nonneg _) hLlog0 hKextra0 hKb0 ha
    (fun p hp => (hps p hp).j_le) hcount_j hcount_part hBL0 hBL hE_le
  refine ⟨le_trans hsum_raw hsum_err, ?_⟩
  have hdiv_eq := list_sum_map_div ps pieceDispVal (2 * B (D : ℝ))
  rw [← hdiv_eq]
  apply list_map_sum_mono
  intro p hp
  have hLk_pos := hLk_all_pos p.j
  have hB_L_le : B (dyLen D p.j : ℝ) ≤ B (D : ℝ) :=
    hmono (Set.mem_Ioi.mpr hLk_pos) (Set.mem_Ioi.mpr hD_pos) (hLk_le_D_all p.j)
  unfold pieceDfun
  have hden1 : 0 < 2 * B (D : ℝ) := mul_pos (by norm_num) (hpos _ hD_pos)
  have hden2 : 0 < 2 * B (dyLen D p.j : ℝ) := mul_pos (by norm_num) (hpos _ hLk_pos)
  apply (div_le_div_iff₀ hden1 hden2).mpr
  have hdv0 : 0 ≤ pieceDispVal p := abs_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith : 2 * B (dyLen D p.j : ℝ) ≤ 2 * B (D : ℝ)) hdv0

end PhysicalModulus

end TetrominoDeposition.Cell
