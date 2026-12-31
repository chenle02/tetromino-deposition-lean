/-
Le Chen. B09 per-piece raw bound on a good slab level for a chain piece with PartSpec
certificate: stay-extension reward bound plus level-only threshold majorant for the error sum.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusLevelSum
public import TetrominoDeposition.Cell.PhysicalModulusGoodSet
public import TetrominoDeposition.Cell.PhysicalModulusPieces
public import TetrominoDeposition.Cell.PhysicalModulusZTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

lemma pieceChain_mem_route {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : PieceChain n b ps s x t y q)
    {p : PieceData} (hp : p ∈ ps) :
    Route n b p.u p.yout (Ioc p.u p.v) p.l p.xin p.d := by
  induction h with
  | nil => simp at hp
  | cons _hu _hx hr _ht ih =>
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hr
      · exact ih hp'

lemma gEnd_gStart_sub_real (w D : Time) (j m : ℕ) :
    (gEnd w D j m : ℝ) - (gStart w D j m : ℝ) = (dyLen D j : ℝ) := by
  rw [gEnd_eq_start_add, NNReal.coe_add]
  ring

/-- Level-only penalty majorant C₀ * (A + j + Llog). -/
def penMaxLevel (C₀ A Llog : ℝ) (j : ℕ) : ℝ :=
  C₀ * (A + (j : ℝ) + Llog)

lemma penMaxLevel_nonneg {C₀ A Llog : ℝ} (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hL : 0 ≤ Llog)
    (j : ℕ) : 0 ≤ penMaxLevel C₀ A Llog j := by
  unfold penMaxLevel
  apply mul_nonneg hC₀
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

lemma cellW_pos_all {B : ℝ → ℝ} (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (D : Time)
    (hD_pos : 0 < (D : ℝ)) (j : ℕ) : 0 < cellW B D j := by
  apply cellW_pos hpos
  rw [dyLen_coe]
  exact div_pos hD_pos (pow_pos (by norm_num : (0 : ℝ) < 2) j)

lemma binPair_exists (z Y : ℝ) (B : ℝ → ℝ) (D : Time) (j : ℕ)
    (hW : 0 < cellW B D j) : ∃ bn : Bool × ℕ,
      z + ((binK bn.1 bn.2 : ℤ) : ℝ) * cellW B D j ≤ Y ∧
      Y < z + ((binK bn.1 bn.2 : ℤ) : ℝ) * cellW B D j + cellW B D j := by
  obtain ⟨b, n, h1, h2⟩ := exists_bin_cover z Y (cellW B D j) hW
  exact ⟨(b, n), h1, h2⟩

/-- Deterministic bin pair containing real Y relative to z at width W_L. -/
noncomputable def binPairOf (z Y : ℝ) (B : ℝ → ℝ) (D : Time) (j : ℕ)
    (hW : 0 < cellW B D j) : Bool × ℕ :=
  Classical.choose (binPair_exists z Y B D j hW)

lemma binPairOf_spec (z Y : ℝ) (B : ℝ → ℝ) (D : Time) (j : ℕ)
    (hW : 0 < cellW B D j) :
    z + ((binK (binPairOf z Y B D j hW).1
        (binPairOf z Y B D j hW).2 : ℤ) : ℝ) * cellW B D j ≤ Y ∧
      Y < z + ((binK (binPairOf z Y B D j hW).1
        (binPairOf z Y B D j hW).2 : ℤ) : ℝ) * cellW B D j +
          cellW B D j := by
  exact Classical.choose_spec (binPair_exists z Y B D j hW)

/-- Raw per-piece bound for an explicitly given bin pair (bb, nb) satisfying the
bin cover inequalities hc1, hc2, together with level-only penAt bound. -/
lemma piece_good_bound_for {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    {v0 t₀ : ℝ} {B : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (k : ℕ) (z : ℝ) (J : ℕ) (p : PieceData)
    (hgood : modSlab n b w (w + D) ∈ goodLevelSet C₀ v0 B z D J (k + 1))
    (ht₀ : 0 < t₀) (htLJ : t₀ ≤ (dyLen D J : ℝ)) (hD_pos : 0 < (D : ℝ))
    (hpart : PartSpec w D J p)
    (hproute : Route n b p.u p.yout (Ioc p.u p.v) p.l p.xin p.d)
    (R_y : ℝ) (_hRy0 : 0 ≤ R_y) (hy_dist : |(p.yout : ℝ) - z| ≤ R_y)
    (bb : Bool) (nb : ℕ)
    (hc1 : z + (binK bb nb : ℝ) * cellW B D p.j ≤ (p.yout : ℝ))
    (hc2 : (p.yout : ℝ) < z + (binK bb nb : ℝ) * cellW B D p.j +
      cellW B D p.j) :
    ((p.d : ℝ) - ((p.v : ℝ) - (p.u : ℝ)) * v0 +
        |(p.xin : ℝ) - (p.yout : ℝ)| / (2 * B (dyLen D p.j : ℝ)) ≤
      penAt C₀ ((k + 1 : ℕ) : ℝ) B D p.j bb nb * B (dyLen D p.j : ℝ) +
        (if p.isPart then (dyLen D p.j : ℝ) * |v0| else 0)) ∧
    (penAt C₀ ((k + 1 : ℕ) : ℝ) B D p.j bb nb ≤
      penMaxLevel C₀ ((k + 1 : ℕ) : ℝ)
        (Real.log (3 + R_y / modW B D)) p.j) := by
  have hLJ_le_Lj : (dyLen D J : ℝ) ≤ (dyLen D p.j : ℝ) :=
    dyLen_level_ge hD_pos hpart.j_le
  have htL_j : t₀ ≤ (dyLen D p.j : ℝ) := le_trans htLJ hLJ_le_Lj
  have hLj_real_pos : 0 < (dyLen D p.j : ℝ) := lt_of_lt_of_le ht₀ htL_j
  have hBs_pos : 0 < B (dyLen D p.j : ℝ) := hpos _ hLj_real_pos
  have hLD : (dyLen D p.j : ℝ) ≤ (D : ℝ) := dyLen_le_D_real hD_pos
  have hWpos : 0 < modW B D := modW_pos hpos D hD_pos
  have hW_L_le : cellW B D p.j ≤ modW B D :=
    cellW_le_modW hmono hpos D p.j hLj_real_pos hLD
  have hcellW_pos : 0 < cellW B D p.j := cellW_pos hpos D p.j hLj_real_pos
  obtain ⟨m, hm_idx, hU, hV⟩ := hpart.cell
  have hwU : w + relStart D p.j m = p.U := by
    rw [w_add_relStart_eq_gStart]
    exact hU.symm
  have hwV : w + (relStart D p.j m + dyLen D p.j) = p.V := by
    rw [← gEnd_eq_w_add_relStart_add w D p.j m]
    exact hV.symm
  have hy : |(p.yout : ℝ) - (z + (binK bb nb : ℝ) * cellW B D p.j)| ≤
      (B (dyLen D p.j : ℝ)) ^ 2 := by
    have hsq : (B (dyLen D p.j : ℝ)) ^ 2 = cellW B D p.j := rfl
    rw [hsq]
    apply abs_le.mpr
    constructor
    · linarith
    · linarith
  have hpenRec := penWinPred_of_goodLevel hn b w D C₀ k v0 B z J p.j m hgood
    hpart.j_le hm_idx hBs_pos bb nb
  rw [hwU, hwV] at hpenRec
  have hkw1 : ((binK bb nb : ℤ) : ℝ) * cellW B D p.j ≤ R_y := by
    have h1 := (abs_le.mp hy_dist).2
    linarith
  have hkw2 : -R_y - cellW B D p.j ≤
      ((binK bb nb : ℤ) : ℝ) * cellW B D p.j := by
    have h1 := (abs_le.mp hy_dist).1
    linarith
  have habs_kw : |((binK bb nb : ℤ) : ℝ) * cellW B D p.j| ≤
      R_y + cellW B D p.j := by
    apply abs_le.mpr
    constructor
    · linarith
    · linarith
  have habs_eq : |((binK bb nb : ℤ) : ℝ) * cellW B D p.j| =
      binAbs bb nb * cellW B D p.j := by
    rw [abs_mul, abs_of_pos hcellW_pos, binK_cast_abs]
  rw [habs_eq] at habs_kw
  have hcrW : cellRatio B D p.j * modW B D = cellW B D p.j :=
    div_mul_cancel₀ (cellW B D p.j) (ne_of_gt hWpos)
  have hXW : (binAbs bb nb * cellRatio B D p.j) * modW B D =
      binAbs bb nb * cellW B D p.j := by
    rw [mul_assoc, hcrW]
  have hrw : R_y / modW B D + 1 = (R_y + modW B D) / modW B D := by
    rw [← div_self (ne_of_gt hWpos), ← add_div]
  have hbin_r : binAbs bb nb * cellRatio B D p.j ≤ R_y / modW B D + 1 := by
    rw [hrw]
    apply (le_div_iff₀ hWpos).mpr
    rw [hXW]
    linarith
  have hpen_le_level : penAt C₀ ((k + 1 : ℕ) : ℝ) B D p.j bb nb ≤
      penMaxLevel C₀ ((k + 1 : ℕ) : ℝ) (Real.log (3 + R_y / modW B D)) p.j := by
    have hlog_le : Real.log (2 + binAbs bb nb * cellRatio B D p.j) ≤
        Real.log (3 + R_y / modW B D) := by
      apply Real.log_le_log
      · have h2 := log_arg_ge_two bb nb (cellRatio_pos hpos D p.j hLj_real_pos hD_pos).le
        linarith
      · linarith
    unfold penAt penParam penMaxLevel
    exact mul_le_mul_of_nonneg_left (by linarith) hC₀
  constructor
  · cases hp_bool : p.isPart with
    | false =>
        have heq := hpart.full_eq hp_bool
        have hloss0 : ((p.V : ℝ) - (p.U : ℝ)) * v0 - ((p.v : ℝ) - (p.u : ℝ)) * v0 ≤
            (0 : ℝ) := by
          rw [← heq.1, ← heq.2]
          linarith
        have hbase := piece_bound_of_enclosing hn hpart.in_enc.1 hpart.uv_le
          hpart.in_enc.2 hpenRec hy hproute hloss0
        simpa [hp_bool] using hbase
    | true =>
        obtain ⟨hpjJ, hlenp⟩ := hpart.part_bound hp_bool
        rw [← hpjJ] at hlenp
        have hdur_eq : (p.V : ℝ) - (p.U : ℝ) = (dyLen D p.j : ℝ) := by
          rw [hV, hU]
          exact gEnd_gStart_sub_real w D p.j m
        have hUu_r : (p.U : ℝ) ≤ (p.u : ℝ) := by exact_mod_cast hpart.in_enc.1
        have hvV_r : (p.v : ℝ) ≤ (p.V : ℝ) := by exact_mod_cast hpart.in_enc.2
        have huv_r : (p.u : ℝ) ≤ (p.v : ℝ) := by exact_mod_cast hpart.uv_le
        have hΔ0 : 0 ≤ ((p.V : ℝ) - (p.U : ℝ)) - ((p.v : ℝ) - (p.u : ℝ)) := by
          linarith
        have hΔL : ((p.V : ℝ) - (p.U : ℝ)) - ((p.v : ℝ) - (p.u : ℝ)) ≤
            (dyLen D p.j : ℝ) := by
          linarith
        have hm1 := mul_le_mul_of_nonneg_left (le_abs_self v0) hΔ0
        have hm2 := mul_le_mul_of_nonneg_right hΔL (abs_nonneg v0)
        have hlossT : ((p.V : ℝ) - (p.U : ℝ)) * v0 - ((p.v : ℝ) - (p.u : ℝ)) * v0 ≤
            (dyLen D p.j : ℝ) * |v0| := by
          linarith
        have hbase := piece_bound_of_enclosing hn hpart.in_enc.1 hpart.uv_le
          hpart.in_enc.2 hpenRec hy hproute hlossT
        simpa [hp_bool] using hbase
  · exact hpen_le_level

end PhysicalModulus

end TetrominoDeposition.Cell
