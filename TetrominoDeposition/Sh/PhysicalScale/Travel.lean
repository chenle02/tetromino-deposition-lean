/-
Le Chen. II, Chapter 20. Adapted from Cell.PhysicalModulus modules ChainSum SubChain
RangePath for the length reward.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Chains

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell Endgame
open Cell.PhysicalModulus Cell.PhysicalScaleRatio

lemma sqChain_sum_bounds {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    {v0 t₀ : ℝ} {B : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (k : ℕ) (z : ℝ) (J : ℕ)
    (hgood : modSlab n b w (w + D) ∈ sqGoodLevelSet C₀ v0 B z D J (k + 1))
    (ht₀ : 0 < t₀) (htLJ : t₀ ≤ (dyLen D J : ℝ)) (hD_pos : 0 < (D : ℝ))
    {c_low a_low a : ℝ}
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low)
    {t₀_low : ℝ} (ht0_low : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    (ps : List PieceData) {s0 t0 : Time} {x y q : ℤ}
    (hchain : sqPieceChain n b ps s0 x t0 y q)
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
    have hgb := sqPiece_good_bound_for hn b w D hpos hmono C₀ hC₀ k z J p hgood
      ht₀ htLJ hD_pos (hps p hp) (sqPieceChain_mem_route hchain hp) R_y hRy0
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
    have hgb := sqPiece_good_bound_for hn b w D hpos hmono C₀ hC₀ k z J p hgood
      ht₀ htLJ hD_pos (hps p hp) (sqPieceChain_mem_route hchain hp) R_y hRy0
      (hR_y p hp) (chainBin D hpos hD_pos z p).1 (chainBin D hpos hD_pos z p).2
      (chainBin_spec D hpos hD_pos z p).1 (chainBin_spec D hpos hD_pos z p).2
    rw [← hLlog_def] at hgb
    have hBpos_L := hpos _ (hLk_all_pos p.j)
    have hmul := mul_le_mul_of_nonneg_right hgb.2 hBpos_L.le
    simp only [chainEraw, chainPen]
    exact add_le_add hmul le_rfl
  have hsum_raw := sqPieceChain_sum_ineq hchain v0 (pieceDfun B D)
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

lemma sqInterval_piece_chain {n : Counts} {b : Marks} {w D a e : Time} {J : ℕ}
    {t₀ : ℝ} {cs : List ℤ} {x y q : ℤ}
    (ht₀ : 0 < t₀) (hLJ : t₀ ≤ (dyLen D J : ℝ))
    (hwa : w ≤ a) (hae : a ≤ e) (hewD : e ≤ w + D)
    (hr : word n b a y (Ioc a e) cs x q) :
    ∃ ps : List PieceData, sqPieceChain n b ps a x e y q ∧
      (∀ p ∈ ps, PartSpec w D J p) ∧
      (∀ j : ℕ, (ps.countP (fun p => decide (p.j = j))) ≤ 4) ∧
      (ps.countP (fun p => p.isPart)) ≤ 2 ∧
      (∀ p ∈ ps, a ≤ p.u ∧ p.v ≤ e) := by
  obtain ⟨tL, tR, mid, hspec, hLt, hRt, hmidf, hcount, hcov⟩ :=
    exists_part_templates (w := w) (D := D) ht₀ hLJ hwa hae hewD
  obtain ⟨ps, hchain, hmap⟩ :=
    sqBuild_pieceChain (tL :: (mid ++ [tR])) hr hcov (fun p hp => (hspec p hp).uv_le)
  have hps : ∀ p ∈ ps, PartSpec w D J p :=
    fun p hp => chain_spec_of_map hmap hspec hp
  have huv : ∀ p ∈ ps, p.u ≤ p.v := fun p hp => (hps p hp).uv_le
  exact ⟨ps, hchain, hps, chain_counts_j_le_four hmap hcount,
    chain_counts_part_le_two hmap hLt hRt hmidf,
    sqPieceChain_time_bounds hchain huv⟩

lemma sqRange_cut_bound {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    {v0 t₀ : ℝ} {B : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (k : ℕ) (z : ℝ) (J : ℕ)
    (hgood : modSlab n b w (w + D) ∈ sqGoodLevelSet C₀ v0 B z D J (k + 1))
    (ht₀ : 0 < t₀) (htD : t₀ ≤ (D : ℝ)) (htLJ : t₀ ≤ (dyLen D J : ℝ))
    (hLJhi : (dyLen D J : ℝ) ≤ 2 * t₀) (hD_pos : 0 < (D : ℝ))
    {c_low a_low a t₀_low : ℝ}
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low)
    (ht0_low : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    {cs : List ℤ} {x y q : ℤ}
    (hyz : |(y : ℝ) - z| ≤ (B (D : ℝ)) ^ 2)
    {r : Time} {eb : Bool} {p : ℤ}
    (hr_in : r ∈ Icc w (w + D))
    (hmc : sqModCutPos n b w (w + D) cs x y q r eb p) :
    ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ) +
        absC 2 * (|(p : ℝ) - (y : ℝ)| / (B (D : ℝ)) ^ 2) ≤
      modKR C₀ c_low t₀ v0 a B * ((k + 1 : ℕ) : ℝ) := by
  obtain ⟨r', hr'Icc, hOrd⟩ := sqModCutPos_ordCut hmc hr_in
  have hr'_le_D : r' ≤ w + D := le_trans hr'Icc.2 hr_in.2
  obtain ⟨l, es, dB, dA, hl, he, _, hq⟩ := hOrd
  obtain ⟨psA, hchainA, hpsA, hcjA, hcpA, _⟩ :=
    sqInterval_piece_chain (w := w) (D := D) (a := w) (e := r') ht₀ htLJ le_rfl hr'Icc.1 hr'_le_D he
  obtain ⟨psB, hchainB, hpsB, hcjB, hcpB, _⟩ :=
    sqInterval_piece_chain (w := w) (D := D) (a := r') (e := w + D) ht₀ htLJ hr'Icc.1 hr'_le_D le_rfl hl
  have hWpos : 0 < modW B D := modW_pos hpos D hD_pos
  have hWeq : modW B D = (B (D : ℝ)) ^ 2 := rfl
  have hBDpos : 0 < B (D : ℝ) := hpos _ hD_pos
  set DA := (psA.map pieceDispVal).sum
  set DB := (psB.map pieceDispVal).sum
  set SA := (psA.map (pieceDfun B D)).sum
  set SB := (psB.map (pieceDfun B D)).sum
  have hDA0 : 0 ≤ DA := list_map_sum_nonneg psA pieceDispVal
    (fun p _ => pieceDispVal_nonneg p)
  have hDB0 : 0 ≤ DB := list_map_sum_nonneg psB pieceDispVal
    (fun p _ => pieceDispVal_nonneg p)
  have hSA0 : 0 ≤ SA := list_map_sum_nonneg psA (pieceDfun B D)
    (fun p _ => pieceDfun_nonneg hpos hD_pos p)
  have hSB0 : 0 ≤ SB := list_map_sum_nonneg psB (pieceDfun B D)
    (fun p _ => pieceDfun_nonneg hpos hD_pos p)
  set Ry := DA + DB + modW B D with hRydef
  set Llog := Real.log (3 + Ry / modW B D) with hLlogdef
  have hRy0 : 0 ≤ Ry := by rw [hRydef]; linarith
  have hyzW : |(y : ℝ) - z| ≤ modW B D := by rw [hWeq]; exact hyz
  have hpyB : |(p : ℝ) - (y : ℝ)| ≤ DB := by
    rw [abs_sub_comm]
    exact sqPieceChain_abs_disp hchainB
  have hRyA : ∀ q' ∈ psA, |(q'.yout : ℝ) - z| ≤ Ry := by
    intro q' hq'
    have h1 : |(q'.yout : ℝ) - (p : ℝ)| ≤ DA := sqPieceChain_yout_le_total hchainA hq'
    rw [hRydef]
    exact abs_sub_chain4 h1 hpyB hyzW
  have hRyB : ∀ q' ∈ psB, |(q'.yout : ℝ) - z| ≤ Ry := by
    intro q' hq'
    have h1 : |(q'.yout : ℝ) - (y : ℝ)| ≤ DB := sqPieceChain_yout_le_total hchainB hq'
    have h12 := abs_sub_chain3 h1 hyzW
    rw [hRydef]
    linarith
  have hLlog0 : 0 ≤ Llog := by
    rw [hLlogdef]
    apply Real.log_nonneg
    have hdiv0 : 0 ≤ Ry / modW B D := div_nonneg hRy0 hWpos.le
    linarith
  obtain ⟨hA1, hA2⟩ := sqChain_sum_bounds (B := B) (v0 := v0) (t₀ := t₀)
    hn b w D hpos hmono C₀ hC₀.le k z J hgood ht₀ htLJ hD_pos hc_low ha haa
    ht0_low hLow psA hchainA hpsA hcjA hcpA Ry Llog hRyA hRy0 hLlogdef
  obtain ⟨hB1, hB2⟩ := sqChain_sum_bounds (B := B) (v0 := v0) (t₀ := t₀)
    hn b w D hpos hmono C₀ hC₀.le k z J hgood ht₀ htLJ hD_pos hc_low ha haa
    ht0_low hLow psB hchainB hpsB hcjB hcpB Ry Llog hRyB hRy0 hLlogdef
  set CE := errLevelConst 4 C₀ (kBScale B D c_low) a ((dyLen D J : ℝ) * |v0|)
  set S := SA + SB with hSdef
  have hA1' : ((dA : ℝ) - ((r' : ℝ) - (w : ℝ)) * v0) + SA ≤
      CE * (((k + 1 : ℕ) : ℝ) + Llog + 1) := hA1
  have hB1' : ((dB : ℝ) - (((w + D : Time) : ℝ) - (r' : ℝ)) * v0) + SB ≤
      CE * (((k + 1 : ℕ) : ℝ) + Llog + 1) := hB1
  have hA2' : DA / (2 * B (D : ℝ)) ≤ SA := hA2
  have hB2' : DB / (2 * B (D : ℝ)) ≤ SB := hB2
  have hqR : (q : ℝ) = (dA : ℝ) + (dB : ℝ) := by rw [hq]; push_cast; ring
  have hWD : ((w + D : Time) : ℝ) = (w : ℝ) + (D : ℝ) := by push_cast; ring
  have hU_eq : (((dA : ℝ) - ((r' : ℝ) - (w : ℝ)) * v0) + SA) +
      (((dB : ℝ) - (((w + D : Time) : ℝ) - (r' : ℝ)) * v0) + SB) =
      ((q : ℝ) - (D : ℝ) * v0) + S := by
    rw [hqR, hWD, hSdef]
    ring
  have hSum1 : ((q : ℝ) - (D : ℝ) * v0) + S ≤
      (2 * CE) * (((k + 1 : ℕ) : ℝ) + Llog + 1) := by
    have hadd := add_le_add hA1' hB1'
    rw [hU_eq] at hadd
    linarith
  have hS_div : ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ) + S / B (D : ℝ) ≤
      ((2 * CE) * (((k + 1 : ℕ) : ℝ) + Llog + 1)) / B (D : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_le_num hBDpos hSum1
  have hS0 : 0 ≤ S := by rw [hSdef]; linarith
  have hx0 : 0 ≤ (DA + DB) / modW B D := div_nonneg (by linarith) hWpos.le
  have hx2 : (DA + DB) / modW B D ≤ 2 * (S / B (D : ℝ)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hWpos hBDpos).mpr
    have hD2sum : (DA + DB) / (2 * B (D : ℝ)) ≤ S := by
      rw [add_div]
      exact add_le_add hA2' hB2'
    have hD2' : DA + DB ≤ S * (2 * B (D : ℝ)) :=
      (div_le_iff₀ (mul_pos (by norm_num) hBDpos)).mp hD2sum
    have hmul := mul_le_mul_of_nonneg_right hD2' hBDpos.le
    rw [hWeq]
    linarith
  have hBtBD : B t₀ ≤ B (D : ℝ) :=
    hmono (Set.mem_Ioi.mpr ht₀) (Set.mem_Ioi.mpr hD_pos) htD
  have hCE_le : CE / B (D : ℝ) ≤ ceUniBound C₀ c_low t₀ v0 a B :=
    errCE_div_le hBDpos (hpos t₀ ht₀) hBtBD hC₀ hc_low ha ht₀ hLJhi
  have hKpos : 0 < modKrange C₀ c_low t₀ v0 a B :=
    modKrange_pos hC₀ hc_low ha ht₀ (hpos t₀ ht₀)
  have hAL0 : 0 ≤ (((k + 1 : ℕ) : ℝ) + Llog + 1) := by
    have hA1nat : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have h : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      linarith
    linarith
  have hE : ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ) + S / B (D : ℝ) ≤
      modKrange C₀ c_low t₀ v0 a B * (((k + 1 : ℕ) : ℝ) + Llog + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hCE_le
      (show (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + Llog + 1) by linarith)
    have hdiv_eq : (2 * CE) * (((k + 1 : ℕ) : ℝ) + Llog + 1) / B (D : ℝ) =
        2 * ((CE / B (D : ℝ)) * (((k + 1 : ℕ) : ℝ) + Llog + 1)) := by ring
    rw [hdiv_eq] at hS_div
    have hK_eq : modKrange C₀ c_low t₀ v0 a B =
      2 * ceUniBound C₀ c_low t₀ v0 a B := rfl
    rw [hK_eq]
    linarith
  have hu_eq : 3 + Ry / modW B D = (DA + DB) / modW B D + 4 := by
    rw [hRydef, add_div (DA + DB) (modW B D) (modW B D),
      div_self (ne_of_gt hWpos)]
    ring
  have hL_eq : Llog = Real.log ((DA + DB) / modW B D + 4) := by
    rw [hLlogdef]
    exact congrArg Real.log hu_eq
  have hll := log_linear_bound (u := (DA + DB) / modW B D + 4)
    (by linarith) (rangeEps_pos hKpos)
  have hlog : Llog ≤ rangeEps (modKrange C₀ c_low t₀ v0 a B) *
      ((DA + DB) / modW B D) + pathKd (rangeEps (modKrange C₀ c_low t₀ v0 a B)) := by
    rw [hL_eq, pathKd]
    linarith
  have hXx : |(p : ℝ) - (y : ℝ)| / modW B D ≤ (DA + DB) / modW B D :=
    div_le_div_of_le_num hWpos (by linarith)
  have hAbs := absorb_bound
    (U := ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ)) (S := S / B (D : ℝ))
    (x := (DA + DB) / modW B D) (X := |(p : ℝ) - (y : ℝ)| / modW B D)
    (Llog := Llog) (A := ((k + 1 : ℕ) : ℝ))
    (K := modKrange C₀ c_low t₀ v0 a B) (cS := 2) (Kx := 2)
    (eps := rangeEps (modKrange C₀ c_low t₀ v0 a B))
    (Kd := pathKd (rangeEps (modKrange C₀ c_low t₀ v0 a B)))
    (by
      have h : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      linarith)
    (div_nonneg hS0 hBDpos.le) hE hKpos hx2 (by linarith [hXx]) (by norm_num)
    hlog (rangeEps_pos hKpos) (rangeEps_cond hKpos)
  rw [hWeq] at hAbs
  exact hAbs

end TetrominoDeposition.Sh.PhysicalScale
