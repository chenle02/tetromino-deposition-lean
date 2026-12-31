/-
Le Chen. B09 motion bound on one good slab level for a pair of modCutPos cuts: near ordinary
cuts within distance one, three interval sub-chains, per-piece motion ratio comparison and
logarithmic absorption.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusRangePath

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

def modKm (c_low a t₀ : ℝ) : ℝ := 2 * (1 / c_low) * (cLConst t₀) ^ a

lemma modKm_pos {c_low a t₀ : ℝ} (hc_low : 0 < c_low) (ht₀ : 0 < t₀) :
    0 < modKm c_low a t₀ := by
  unfold modKm
  exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
    (div_pos (by norm_num) hc_low)) (Real.rpow_pos_of_pos (cLConst_pos ht₀) a)

def modKxM (c_low a t₀ : ℝ) : ℝ := (2 : ℝ) ^ a * modKm c_low a t₀

lemma modKxM_pos {c_low a t₀ : ℝ} (hc_low : 0 < c_low) (ht₀ : 0 < t₀) :
    0 < modKxM c_low a t₀ := by
  unfold modKxM
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a)
    (modKm_pos hc_low ht₀)

def modKM (C₀ c_low t₀ v0 a : ℝ) (B : ℝ → ℝ) : ℝ :=
  absKZ (3 * ceUniBound C₀ c_low t₀ v0 a B)
    (pathKd (rangeEps (3 * ceUniBound C₀ c_low t₀ v0 a B)))

lemma pair_ordCut_motion {n : Counts} {bm : Bits} (hn : good n) (w D : Time)
    {v0 t₀ : ℝ} {B : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (k : ℕ) (z : ℝ) (J : ℕ)
    (hgood : modSlab n (marks bm) w (w + D) ∈
      goodLevelSet C₀ v0 B z D J (k + 1))
    (ht₀ : 0 < t₀) (htD : t₀ ≤ (D : ℝ)) (htLJ : t₀ ≤ (dyLen D J : ℝ))
    (hLJhi : (dyLen D J : ℝ) ≤ 2 * t₀) (hD_pos : 0 < (D : ℝ))
    {c_low a_low a t₀_low : ℝ}
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low)
    (ht0_low : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    {cs : List ℤ} {x y q : ℤ}
    (hyz : |(y : ℝ) - z| ≤ (B (D : ℝ)) ^ 2)
    {ra rb : Time} {pa pb : ℤ}
    (hwa : w ≤ ra) (hrab : ra ≤ rb) (hbwD : rb ≤ w + D)
    (hOrdA : modOrdCut n (marks bm) w (w + D) cs x y q ra pa)
    (hOrdB : modOrdCut n (marks bm) w (w + D) cs x y q rb pb)
    {dAge : ℝ} (hdAge : 0 ≤ dAge)
    (hL0_le : (rb : ℝ) - (ra : ℝ) ≤ dAge + 1) :
    ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ) +
        absC (modKxM c_low a t₀) *
          (|(pb : ℝ) - (pa : ℝ)| / ((B (D : ℝ)) ^ 2 * ((dAge + 1) / (D : ℝ)) ^ a)) ≤
      modKM C₀ c_low t₀ v0 a B * ((k + 1 : ℕ) : ℝ) := by
  have hbwD' : ra ≤ w + D := le_trans hrab hbwD
  have hwrb : w ≤ rb := le_trans hwa hrab
  have hL0_0 : 0 ≤ (rb : ℝ) - (ra : ℝ) := by
    have h : (ra : ℝ) ≤ (rb : ℝ) := by exact_mod_cast hrab
    linarith
  obtain ⟨lA, esA, dBA, dAA, hlA, heA, hcsA, hqA⟩ := hOrdA
  obtain ⟨lB, esB, dBB, dAB, hlB, heB, hcsB, hqB⟩ := hOrdB
  obtain ⟨z, l1, e1, a1, d1, hl1, he1, hcs1, hq1⟩ :=
    cut_route hwa hrab heB
  have hlater_z := join_route hrab hbwD hlB hl1
  have hOrdA_z : modOrdCut n (marks bm) w (w + D) cs x y q ra z := by
    refine ⟨lB ++ l1, e1, _, _, hlater_z, he1, ?_, ?_⟩
    · simp only [hcsB, hcs1, List.append_assoc]
    · have hqj : _ = _ := hq1
      omega
  have hOrdA' : modOrdCut n (marks bm) w (w + D) cs x y q ra pa :=
    ⟨lA, esA, dBA, dAA, hlA, heA, hcsA, hqA⟩
  have hzp : z = pa := modOrdCut_unique_at hOrdA_z hOrdA' 
  subst z
  obtain ⟨psA, hchainA, hpsA, hcjA, hcpA, _⟩ :=
    interval_piece_chain (w := w) (D := D) (a := w) (e := ra)
      ht₀ htLJ le_rfl hwa hbwD' he1
  obtain ⟨psM, hchainM, hpsM, hcjM, hcpM, htimeM⟩ :=
    interval_piece_chain (w := w) (D := D) (a := ra) (e := rb)
      ht₀ htLJ hwa hrab hbwD hl1
  obtain ⟨psC, hchainC, hpsC, hcjC, hcpC, _⟩ :=
    interval_piece_chain (w := w) (D := D) (a := rb) (e := w + D)
      ht₀ htLJ hwrb hbwD le_rfl hlB
  have hWpos : 0 < modW B D := modW_pos hpos D hD_pos
  have hWeq : modW B D = (B (D : ℝ)) ^ 2 := rfl
  have hBDpos : 0 < B (D : ℝ) := hpos _ hD_pos
  set DA := (psA.map pieceDispVal).sum
  set DM := (psM.map pieceDispVal).sum
  set DC := (psC.map pieceDispVal).sum
  set SA := (psA.map (pieceDfun B D)).sum
  set SM := (psM.map (pieceDfun B D)).sum
  set SC := (psC.map (pieceDfun B D)).sum
  have hDA0 : 0 ≤ DA := list_map_sum_nonneg psA pieceDispVal
    (fun p _ => pieceDispVal_nonneg p)
  have hDM0 : 0 ≤ DM := list_map_sum_nonneg psM pieceDispVal
    (fun p _ => pieceDispVal_nonneg p)
  have hDC0 : 0 ≤ DC := list_map_sum_nonneg psC pieceDispVal
    (fun p _ => pieceDispVal_nonneg p)
  have hSA0 : 0 ≤ SA := list_map_sum_nonneg psA (pieceDfun B D)
    (fun p _ => pieceDfun_nonneg hpos hD_pos p)
  have hSM0 : 0 ≤ SM := list_map_sum_nonneg psM (pieceDfun B D)
    (fun p _ => pieceDfun_nonneg hpos hD_pos p)
  have hSC0 : 0 ≤ SC := list_map_sum_nonneg psC (pieceDfun B D)
    (fun p _ => pieceDfun_nonneg hpos hD_pos p)
  have hDtot0 : 0 ≤ DA + DM + DC := by linarith
  have hSsum0 : 0 ≤ SA + SM + SC := by linarith
  set Ry := DA + DM + DC + modW B D with hRydef
  set Llog := Real.log (3 + Ry / modW B D) with hLlogdef
  have hRy0 : 0 ≤ Ry := by rw [hRydef]; linarith
  have hyzW : |(y : ℝ) - z| ≤ modW B D := by rw [hWeq]; exact hyz
  have hpb_y : |(pb : ℝ) - (y : ℝ)| ≤ DC := by
    rw [abs_sub_comm]
    exact pieceChain_abs_disp hchainC
  have hpa_pb : |(pa : ℝ) - (pb : ℝ)| ≤ DM := by
    rw [abs_sub_comm]
    exact pieceChain_abs_disp hchainM
  have hpa_y : |(pa : ℝ) - (y : ℝ)| ≤ DM + DC :=
    abs_sub_chain3 hpa_pb hpb_y
  have hRyA : ∀ q' ∈ psA, |(q'.yout : ℝ) - z| ≤ Ry := by
    intro q' hq'
    have h1 : |(q'.yout : ℝ) - (pa : ℝ)| ≤ DA := pieceChain_yout_le_total hchainA hq'
    have hfin := abs_sub_chain4 h1 hpa_y hyzW
    rw [hRydef]
    linarith only [hfin, hDM0]
  have hRyM : ∀ q' ∈ psM, |(q'.yout : ℝ) - z| ≤ Ry := by
    intro q' hq'
    have h1 : |(q'.yout : ℝ) - (pb : ℝ)| ≤ DM := pieceChain_yout_le_total hchainM hq'
    have h12 := abs_sub_chain3 h1 hpb_y
    have hfin := abs_sub_chain3 h12 hyzW
    rw [hRydef]
    linarith only [hfin, hDA0]
  have hRyC : ∀ q' ∈ psC, |(q'.yout : ℝ) - z| ≤ Ry := by
    intro q' hq'
    have h1 : |(q'.yout : ℝ) - (y : ℝ)| ≤ DC := pieceChain_yout_le_total hchainC hq'
    have hfin := abs_sub_chain3 h1 hyzW
    rw [hRydef]
    linarith only [hfin, hDA0, hDM0]
  have hLlog0 : 0 ≤ Llog := by
    rw [hLlogdef]
    apply Real.log_nonneg
    have hdiv0 : 0 ≤ Ry / modW B D := div_nonneg hRy0 hWpos.le
    linarith
  obtain ⟨hA1, hA2⟩ := chain_sum_bounds (B := B) (v0 := v0) (t₀ := t₀)
    hn (marks bm) w D hpos hmono C₀ hC₀.le k z J hgood ht₀ htLJ hD_pos
    hc_low ha haa ht0_low hLow psA hchainA hpsA hcjA hcpA Ry Llog hRyA hRy0 hLlogdef
  obtain ⟨hM1, hM2⟩ := chain_sum_bounds (B := B) (v0 := v0) (t₀ := t₀)
    hn (marks bm) w D hpos hmono C₀ hC₀.le k z J hgood ht₀ htLJ hD_pos
    hc_low ha haa ht0_low hLow psM hchainM hpsM hcjM hcpM Ry Llog hRyM hRy0 hLlogdef
  obtain ⟨hC1, hC2⟩ := chain_sum_bounds (B := B) (v0 := v0) (t₀ := t₀)
    hn (marks bm) w D hpos hmono C₀ hC₀.le k z J hgood ht₀ htLJ hD_pos
    hc_low ha haa ht0_low hLow psC hchainC hpsC hcjC hcpC Ry Llog hRyC hRy0 hLlogdef
  set CE := errLevelConst 4 C₀ (kBScale B D c_low) a ((dyLen D J : ℝ) * |v0|)
  have hA1' : ((a1 : ℝ) - ((ra : ℝ) - (w : ℝ)) * v0) + SA ≤
      CE * (((k + 1 : ℕ) : ℝ) + Llog + 1) := hA1
  have hM1' : ((d1 : ℝ) - ((rb : ℝ) - (ra : ℝ)) * v0) + SM ≤
      CE * (((k + 1 : ℕ) : ℝ) + Llog + 1) := hM1
  have hC1' : ((dBB : ℝ) - (((w + D : Time) : ℝ) - (rb : ℝ)) * v0) + SC ≤
      CE * (((k + 1 : ℕ) : ℝ) + Llog + 1) := hC1
  have hA2' : DA / (2 * B (D : ℝ)) ≤ SA := hA2
  have hC2' : DC / (2 * B (D : ℝ)) ≤ SC := hC2
  have hM2' : DM / (2 * B (D : ℝ)) ≤ SM := hM2
  have hq_tot : q = a1 + d1 + dBB := by omega
  have hqR : (q : ℝ) = (a1 : ℝ) + (d1 : ℝ) + (dBB : ℝ) := by
    rw [hq_tot]; push_cast; ring
  have hWD : ((w + D : Time) : ℝ) = (w : ℝ) + (D : ℝ) := by push_cast; ring
  set S_all := SA + SM + SC
  have hU_all_eq : ((((a1 : ℝ) - ((ra : ℝ) - (w : ℝ)) * v0) + SA) +
      (((d1 : ℝ) - ((rb : ℝ) - (ra : ℝ)) * v0) + SM)) +
      (((dBB : ℝ) - (((w + D : Time) : ℝ) - (rb : ℝ)) * v0) + SC) =
      ((q : ℝ) - (D : ℝ) * v0) + S_all := by
    have hS_all_def : S_all = SA + SM + SC := rfl
    rw [hS_all_def, hqR, hWD]
    ring
  have hSumU : ((q : ℝ) - (D : ℝ) * v0) + S_all ≤
      (3 * CE) * (((k + 1 : ℕ) : ℝ) + Llog + 1) := by
    have hadd := add_le_add (add_le_add hA1' hM1') hC1'
    rw [hU_all_eq] at hadd
    linarith
  have hS_all_div : ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ) + S_all / B (D : ℝ) ≤
      ((3 * CE) * (((k + 1 : ℕ) : ℝ) + Llog + 1)) / B (D : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_le_num hBDpos hSumU
  have hBtBD : B t₀ ≤ B (D : ℝ) :=
    hmono (Set.mem_Ioi.mpr ht₀) (Set.mem_Ioi.mpr hD_pos) htD
  have hCE_le : CE / B (D : ℝ) ≤ ceUniBound C₀ c_low t₀ v0 a B :=
    errCE_div_le hBDpos (hpos t₀ ht₀) hBtBD hC₀ hc_low ha ht₀ hLJhi
  have hKposM : 0 < 3 * ceUniBound C₀ c_low t₀ v0 a B :=
    mul_pos (by norm_num : (0 : ℝ) < 3) (ceUniBound_pos hC₀ hc_low ha ht₀ (hpos t₀ ht₀))
  have hA1nat : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    have h : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast
    linarith
  have hE : ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ) + S_all / B (D : ℝ) ≤
      (3 * ceUniBound C₀ c_low t₀ v0 a B) *
        (((k + 1 : ℕ) : ℝ) + Llog + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hCE_le
      (show (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + Llog + 1) by linarith)
    have hdiv_eq : (3 * CE) * (((k + 1 : ℕ) : ℝ) + Llog + 1) / B (D : ℝ) =
        3 * ((CE / B (D : ℝ)) * (((k + 1 : ℕ) : ℝ) + Llog + 1)) := by ring
    rw [hdiv_eq] at hS_all_div
    linarith
  have hx2 : (DA + DM + DC) / modW B D ≤ 2 * (S_all / B (D : ℝ)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hWpos hBDpos).mpr
    have hD2sum : (DA + DM + DC) / (2 * B (D : ℝ)) ≤ S_all := by
      rw [add_div (DA + DM) DC (2 * B (D : ℝ)),
        add_div DA DM (2 * B (D : ℝ))]
      have hSA_SC : S_all = SA + SM + SC := rfl
      rw [hSA_SC]
      exact add_le_add (add_le_add hA2' hM2') hC2'
    have hD2' : DA + DM + DC ≤ S_all * (2 * B (D : ℝ)) :=
      (div_le_iff₀ (mul_pos (by norm_num) hBDpos)).mp hD2sum
    have hmul := mul_le_mul_of_nonneg_right hD2' hBDpos.le
    rw [hWeq]
    linarith
  set Rc := (((((rb : ℝ) - (ra : ℝ)) + 1) / (D : ℝ)) ^ a)
  have hRc_pos : 0 < Rc :=
    Real.rpow_pos_of_pos (div_pos (by linarith) hD_pos) a
  have hKx_pos : 0 < modKxM c_low a t₀ := modKxM_pos hc_low ht₀
  have hKm_pos : 0 < modKm c_low a t₀ := modKm_pos hc_low ht₀
  have hMp_piece : ∀ p' ∈ psM,
      pieceDispVal p' / ((B (D : ℝ)) ^ 2 * Rc) ≤
        modKm c_low a t₀ * (pieceDfun B D p' / B (D : ℝ)) := by
    intro p' hp'
    have hpj : p'.j ≤ J := (hpsM p' hp').j_le
    have hLpos : 0 < B (dyLen D p'.j : ℝ) := by
      apply hpos
      rw [dyLen_coe]
      exact div_pos hD_pos (pow_pos (by norm_num : (0 : ℝ) < 2) p'.j)
    have hrpow := part_rpow_ratio_le (a := a) (t₀ := t₀)
      (hpsM p' hp') (htimeM p' hp').1 (htimeM p' hp').2 hD_pos ht₀ ha hLJhi
    have hBLb := part_BL_bound (Ra := Rc) (CLa := (cLConst t₀) ^ a)
      hpos hD_pos hc_low ha haa ht0_low htLJ hLow hpj (by exact hrpow)
    have hmr := motion_ratio_le (Kb := 1 / c_low) (CLa := (cLConst t₀) ^ a)
      (pieceDispVal_nonneg p') hBDpos hLpos hRc_pos hBLb
    exact hmr
  have hsumM := list_map_sum_mono psM
    (fun p' => pieceDispVal p' / ((B (D : ℝ)) ^ 2 * Rc))
    (fun p' => modKm c_low a t₀ * (pieceDfun B D p' / B (D : ℝ)))
    hMp_piece
  have hLsum_eq : (psM.map (fun p' => pieceDispVal p' / ((B (D : ℝ)) ^ 2 * Rc))).sum =
      DM / ((B (D : ℝ)) ^ 2 * Rc) :=
    list_sum_map_div psM pieceDispVal ((B (D : ℝ)) ^ 2 * Rc)
  have hRsum_eq : (psM.map (fun p' =>
      modKm c_low a t₀ * (pieceDfun B D p' / B (D : ℝ)))).sum =
      modKm c_low a t₀ * (SM / B (D : ℝ)) := by
    rw [list_map_scale_const psM (fun p' => pieceDfun B D p' / B (D : ℝ))
      (modKm c_low a t₀)]
    rw [list_sum_map_div psM (pieceDfun B D) (B (D : ℝ))]
  rw [hLsum_eq, hRsum_eq] at hsumM
  have hSM_le_all : SM / B (D : ℝ) ≤ S_all / B (D : ℝ) := by
    apply div_le_div_of_le_num hBDpos
    have hS_all_def : S_all = SA + SM + SC := rfl
    rw [hS_all_def]
    linarith
  have hDM_bound : DM / ((B (D : ℝ)) ^ 2 * Rc) ≤
      modKm c_low a t₀ * (S_all / B (D : ℝ)) :=
    le_trans hsumM (mul_le_mul_of_nonneg_left hSM_le_all hKm_pos.le)
  have hRt_pos : 0 < (((dAge + 1) / (D : ℝ)) ^ a) :=
    Real.rpow_pos_of_pos (div_pos (by linarith) hD_pos) a
  have hRc_le : Rc ≤ (2 : ℝ) ^ a * (((dAge + 1) / (D : ℝ)) ^ a) := by
    have hbase_le : ((rb : ℝ) - (ra : ℝ) + 1) / (D : ℝ) ≤
        2 * ((dAge + 1) / (D : ℝ)) := by
      have h1 : ((rb : ℝ) - (ra : ℝ) + 1) / (D : ℝ) ≤ (2 * (dAge + 1)) / (D : ℝ) :=
        div_le_div_of_le_num hD_pos (by linarith only [hL0_le, hdAge])
      have h2 : (2 * (dAge + 1)) / (D : ℝ) = 2 * ((dAge + 1) / (D : ℝ)) :=
        mul_div_assoc _ _ _
      linarith only [h1, h2]
    have hr := Real.rpow_le_rpow (div_nonneg (by linarith) hD_pos.le) hbase_le ha.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (div_nonneg (by linarith : (0 : ℝ) ≤ dAge + 1) hD_pos.le)] at hr
    exact hr
  have hWpos2 : 0 < (B (D : ℝ)) ^ 2 := pow_pos hBDpos 2
  have hnum_le : |(pb : ℝ) - (pa : ℝ)| ≤ DM := pieceChain_abs_disp hchainM
  have hstep1 : |(pb : ℝ) - (pa : ℝ)| / ((B (D : ℝ)) ^ 2 * (((dAge + 1) / (D : ℝ)) ^ a)) ≤
      DM / ((B (D : ℝ)) ^ 2 * (((dAge + 1) / (D : ℝ)) ^ a)) := by
    apply (div_le_div_iff₀ (mul_pos hWpos2 hRt_pos) (mul_pos hWpos2 hRt_pos)).mpr
    exact mul_le_mul_of_nonneg_right hnum_le (mul_pos hWpos2 hRt_pos).le
  have hstep2 : DM / ((B (D : ℝ)) ^ 2 * (((dAge + 1) / (D : ℝ)) ^ a)) ≤
      (2 : ℝ) ^ a * (DM / ((B (D : ℝ)) ^ 2 * Rc)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos hWpos2 hRt_pos)
      (mul_pos hWpos2 hRc_pos)).mpr
    have hmul := mul_le_mul_of_nonneg_left hRc_le
      (show (0 : ℝ) ≤ DM * ((B (D : ℝ)) ^ 2) from mul_nonneg hDM0 hWpos2.le)
    linarith
  have hX_le : |(pb : ℝ) - (pa : ℝ)| /
      ((B (D : ℝ)) ^ 2 * (((dAge + 1) / (D : ℝ)) ^ a)) ≤
      modKxM c_low a t₀ * (S_all / B (D : ℝ)) := by
    have hX_le1 : |(pb : ℝ) - (pa : ℝ)| /
        ((B (D : ℝ)) ^ 2 * (((dAge + 1) / (D : ℝ)) ^ a)) ≤
        (2 : ℝ) ^ a * (DM / ((B (D : ℝ)) ^ 2 * Rc)) :=
      le_trans hstep1 hstep2
    have hX_le2 := mul_le_mul_of_nonneg_left hDM_bound
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a).le
    have hKx_def : modKxM c_low a t₀ = (2 : ℝ) ^ a * modKm c_low a t₀ := rfl
    rw [hKx_def]
    simpa only [mul_assoc] using le_trans hX_le1 hX_le2
  have hu_eq : 3 + Ry / modW B D = (DA + DM + DC) / modW B D + 4 := by
    rw [hRydef, add_div (DA + DM + DC) (modW B D) (modW B D),
      div_self (ne_of_gt hWpos)]
    ring
  have hL_eq : Llog = Real.log ((DA + DM + DC) / modW B D + 4) := by
    rw [hLlogdef]
    exact congrArg Real.log hu_eq
  have hxM0 : 0 ≤ (DA + DM + DC) / modW B D := div_nonneg hDtot0 hWpos.le
  have hll := log_linear_bound (u := (DA + DM + DC) / modW B D + 4)
    (by linarith only [hxM0]) (rangeEps_pos hKposM)
  have hlog : Llog ≤ rangeEps (3 * ceUniBound C₀ c_low t₀ v0 a B) *
      ((DA + DM + DC) / modW B D) +
      pathKd (rangeEps (3 * ceUniBound C₀ c_low t₀ v0 a B)) := by
    rw [hL_eq, pathKd]
    linarith
  have hAbs := absorb_bound
    (U := ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ)) (S := S_all / B (D : ℝ))
    (x := (DA + DM + DC) / modW B D)
    (X := |(pb : ℝ) - (pa : ℝ)| /
      ((B (D : ℝ)) ^ 2 * (((dAge + 1) / (D : ℝ)) ^ a)))
    (Llog := Llog) (A := ((k + 1 : ℕ) : ℝ))
    (K := 3 * ceUniBound C₀ c_low t₀ v0 a B) (cS := 2)
    (Kx := modKxM c_low a t₀)
    (eps := rangeEps (3 * ceUniBound C₀ c_low t₀ v0 a B))
    (Kd := pathKd (rangeEps (3 * ceUniBound C₀ c_low t₀ v0 a B)))
    (by linarith) (div_nonneg (by linarith) hBDpos.le) hE hKposM hx2 hX_le
    hKx_pos hlog (rangeEps_pos hKposM) (rangeEps_cond hKposM)
  exact hAbs

lemma motion_cut_bound {n : Counts} {bm : Bits} (hn : good n) (w D : Time)
    {v0 t₀ : ℝ} {B : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (k : ℕ) (z : ℝ) (J : ℕ)
    (hgood : modSlab n (marks bm) w (w + D) ∈
      goodLevelSet C₀ v0 B z D J (k + 1))
    (ht₀ : 0 < t₀) (htD : t₀ ≤ (D : ℝ)) (htLJ : t₀ ≤ (dyLen D J : ℝ))
    (hLJhi : (dyLen D J : ℝ) ≤ 2 * t₀) (hD_pos : 0 < (D : ℝ))
    {c_low a_low a t₀_low : ℝ}
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low)
    (ht0_low : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    {cs : List ℤ} {x y q : ℤ}
    (hyz : |(y : ℝ) - z| ≤ (B (D : ℝ)) ^ 2)
    {r₁ r₂ : Time} {e₁ e₂ : Bool} {p₁ p₂ : ℤ}
    (hr₁ : r₁ ∈ Icc w (w + D)) (hr₂ : r₂ ∈ Icc w (w + D))
    (hage : modBackAge w D r₁ ≤ modBackAge w D r₂)
    (hmc₁ : modCutPos n (marks bm) w (w + D) cs x y q r₁ e₁ p₁)
    (hmc₂ : modCutPos n (marks bm) w (w + D) cs x y q r₂ e₂ p₂) :
    ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ) +
        absC (modKxM c_low a t₀) *
          (|(p₂ : ℝ) - (p₁ : ℝ)| /
            ((B (D : ℝ)) ^ 2 * (((modBackAge w D r₂ - modBackAge w D r₁ + 1) /
              (D : ℝ)) ^ a))) ≤
      modKM C₀ c_low t₀ v0 a B * ((k + 1 : ℕ) : ℝ) := by
  obtain ⟨r'₁, hr'₁I, _h1lo, h1hi, hOrd₁⟩ :=
    modCutPos_near_ordCut hmc₁ hr₁ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨r'₂, hr'₂I, _h2lo, h2hi, hOrd₂⟩ :=
    modCutPos_near_ordCut hmc₂ hr₂ (by norm_num : (0 : ℝ) < 1)
  have hΔB_eq : modBackAge w D r₂ - modBackAge w D r₁ = (r₁ : ℝ) - (r₂ : ℝ) := by
    unfold modBackAge
    ring
  have hΔB0 : 0 ≤ modBackAge w D r₂ - modBackAge w D r₁ := by linarith
  have hr₂_le_r₁R : (r₂ : ℝ) ≤ (r₁ : ℝ) := by
    rw [hΔB_eq] at hΔB0
    linarith
  have h1r'₁_le : (r'₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr'₁I.2
  have h2r'₂_le : (r'₂ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr'₂I.2
  rcases le_total r'₁ r'₂ with hr12 | hr21
  · have hL0 : (r'₂ : ℝ) - (r'₁ : ℝ) ≤
        modBackAge w D r₂ - modBackAge w D r₁ + 1 := by
      rw [hΔB_eq]
      linarith
    exact pair_ordCut_motion hn w D hpos hmono C₀ hC₀ k z J hgood ht₀ htD htLJ
      hLJhi hD_pos hc_low ha haa ht0_low hLow hyz
      hr'₁I.1 hr12 (le_trans hr'₂I.2 hr₂.2) hOrd₁ hOrd₂ hΔB0 hL0
  · have hL0 : (r'₁ : ℝ) - (r'₂ : ℝ) ≤
        modBackAge w D r₂ - modBackAge w D r₁ + 1 := by
      rw [hΔB_eq]
      linarith
    have hres := pair_ordCut_motion hn w D hpos hmono C₀ hC₀ k z J hgood ht₀ htD
      htLJ hLJhi hD_pos hc_low ha haa ht0_low hLow hyz
      hr'₂I.1 hr21 (le_trans hr'₁I.2 hr₁.2) hOrd₂ hOrd₁ hΔB0 hL0
    simpa only [abs_sub_comm] using hres

end PhysicalModulus

end TetrominoDeposition.Cell
