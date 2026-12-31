/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofSum.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Shift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Modulus

open Cell Endgame Function Cell.PhysicalScaleRatio Cell.PhysicalModulus
open scoped ENNReal Classical

lemma slab_cellGood_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N) {v0 t₀ C_pen c_pen : ℝ} {B : ℝ → ℝ}
    (hIP : WindowTail P N v0 B t₀ C_pen c_pen)
    (w D : Time) (C₀ A z : ℝ) (j m : ℕ) (hm : m < 2 ^ j) (b : Bool) (n : ℕ)
    (hBpos : 0 < B (dyLen D j : ℝ)) (htL : t₀ ≤ (dyLen D j : ℝ))
    (hpen1 : 1 ≤ penAt C₀ A B D j b n) :
    P.real {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        (sqCellGood C₀ A v0 B z D j m b n)ᶜ} ≤
      C_pen * Real.exp (-(c_pen * penAt C₀ A B D j b n)) := by
  have hcell : sqCellGood C₀ A v0 B z D j m b n =
      sqPenGoodRec v0 (B (dyLen D j : ℝ)) (penAt C₀ A B D j b n)
        (z + (binK b n : ℝ) * cellW B D j)
        (relStart D j m) (relStart D j m + dyLen D j) := rfl
  rw [hcell]
  have hmeas : MeasurableSet {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
      sqPenGoodRec v0 (B (dyLen D j : ℝ)) (penAt C₀ A B D j b n)
        (z + (binK b n : ℝ) * cellW B D j)
        (relStart D j m) (relStart D j m + dyLen D j)} :=
    measurableSet_slab_preimage hM w (w + D) (sqMeasurableSet_penGoodRec _ _ _ _ _ _)
  have hlow := slab_penGood_prob_ge hM hIP w D (relStart D j m) (dyLen D j)
    (relStart_add_le hm) (z + (binK b n : ℝ) * cellW B D j) (penAt C₀ A B D j b n)
    hBpos htL hpen1
  have hsum := measureReal_add_measureReal_compl (μ := P) hmeas
  have hu1 : P.real (Set.univ : Set Ω) = 1 := by simp
  rw [hu1] at hsum
  have heq : {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
      (sqPenGoodRec v0 (B (dyLen D j : ℝ)) (penAt C₀ A B D j b n)
        (z + (binK b n : ℝ) * cellW B D j)
        (relStart D j m) (relStart D j m + dyLen D j))ᶜ} =
      ({ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqPenGoodRec v0 (B (dyLen D j : ℝ)) (penAt C₀ A B D j b n)
          (z + (binK b n : ℝ) * cellW B D j)
          (relStart D j m) (relStart D j m + dyLen D j)})ᶜ := by
    ext ω
    simp
  rw [heq]
  linarith

lemma cell_bad_union_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N) {v0 t₀ : ℝ} {B : ℝ → ℝ} {C_pen c_pen : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : WindowTail P N v0 B t₀ C_pen c_pen)
    (w D : Time) (C₀ A z : ℝ) (j m : ℕ) (hm : m < 2 ^ j)
    (ht₀ : 0 < t₀) (htL : t₀ ≤ (dyLen D j : ℝ)) (hD_pos : 0 < (D : ℝ))
    (hCp : 0 < C_pen) (hKe : 2 ≤ c_pen * C₀) (hC₀ : 1 ≤ C₀) (hA : 1 ≤ A) :
    P.real (⋃ (n : ℕ),
      ({ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqCellGood C₀ A v0 B z D j m true n}ᶜ ∪
       {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqCellGood C₀ A v0 B z D j m false n}ᶜ)) ≤
      levelCostBound C_pen c_pen C₀ A j := by
  have hL_pos : 0 < (dyLen D j : ℝ) := lt_of_lt_of_le ht₀ htL
  have hLD : (dyLen D j : ℝ) ≤ (D : ℝ) := dyLen_le_D_real hD_pos
  have hr_pos : 0 < cellRatio B D j := cellRatio_pos hpos D j hL_pos hD_pos
  have hr1 : cellRatio B D j ≤ 1 := cellRatio_le_one hmono hpos D j hL_pos hLD
  have hr_inv_le : (cellRatio B D j)⁻¹ ≤ (2 : ℝ) ^ j := by
    have h1 := cellRatio_inv_le hpos hsqrt D j hL_pos hLD
    have hDdiv : (D : ℝ) / (dyLen D j : ℝ) = (2 : ℝ) ^ j := by
      rw [dyLen_coe]
      field_simp [ne_of_gt hD_pos]
    exact le_of_le_of_eq h1 hDdiv
  have hn_bound : ∀ n : ℕ, P.real
      ({ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqCellGood C₀ A v0 B z D j m true n}ᶜ ∪
       {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqCellGood C₀ A v0 B z D j m false n}ᶜ) ≤
      2 * binCost C_pen c_pen C₀ (cellRatio B D j) A j n := by
    intro n
    have hpen_t : 1 ≤ penAt C₀ A B D j true n :=
      penParam_ge_one hC₀ hA hr_pos.le j true n
    have hpen_f : 1 ≤ penAt C₀ A B D j false n :=
      penParam_ge_one hC₀ hA hr_pos.le j false n
    have hP1 := slab_cellGood_bad_le hM hIP w D C₀ A z j m hm true n
      (hpos _ hL_pos) htL hpen_t
    have hP2 := slab_cellGood_bad_le hM hIP w D C₀ A z j m hm false n
      (hpos _ hL_pos) htL hpen_f
    have hC1 : P.real {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqCellGood C₀ A v0 B z D j m true n}ᶜ ≤
        binCost C_pen c_pen C₀ (cellRatio B D j) A j n :=
      le_trans hP1 (exp_binCost_bound (C_pen := C_pen) (c_pen := c_pen)
        (C₀ := C₀) (r := cellRatio B D j) (A := A) hCp.le hKe hr_pos hr1 j true n)
    have hC2 : P.real {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqCellGood C₀ A v0 B z D j m false n}ᶜ ≤
        binCost C_pen c_pen C₀ (cellRatio B D j) A j n :=
      le_trans hP2 (exp_binCost_bound (C_pen := C_pen) (c_pen := c_pen)
        (C₀ := C₀) (r := cellRatio B D j) (A := A) hCp.le hKe hr_pos hr1 j false n)
    refine le_trans (measureReal_union_le (μ := P) _ _) ?_
    have hadd := add_le_add hC1 hC2
    linarith
  have hsum_n := measureReal_iUnion_le_tsum (P := P)
    (B := fun n : ℕ =>
      {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqCellGood C₀ A v0 B z D j m true n}ᶜ ∪
      {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqCellGood C₀ A v0 B z D j m false n}ᶜ)
    (c := fun n : ℕ => 2 * binCost C_pen c_pen C₀ (cellRatio B D j) A j n)
    (fun n => mul_nonneg (by norm_num) (binCost_nonneg hCp.le hr_pos j n))
    ((binCost_summable C_pen c_pen C₀ (cellRatio B D j) A j hr_pos).mul_left 2)
    hn_bound
  refine le_trans hsum_n ?_
  calc (∑' n : ℕ, 2 * binCost C_pen c_pen C₀ (cellRatio B D j) A j n)
      = 2 * (∑' n : ℕ, binCost C_pen c_pen C₀ (cellRatio B D j) A j n) :=
        tsum_mul_left
    _ ≤ 2 * ((C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ))))) *
          (cellRatio B D j)⁻¹) :=
        mul_le_mul_of_nonneg_left (binCost_tsum_le hCp.le hr_pos j) (by norm_num)
    _ ≤ levelCostBound C_pen c_pen C₀ A j := by
        have hM0 : 0 ≤ C_pen * Real.exp (-((c_pen * C₀) * (A + (j : ℝ)))) :=
          mul_nonneg hCp.le (Real.exp_pos _).le
        have hmul := mul_le_mul_of_nonneg_left hr_inv_le hM0
        unfold levelCostBound
        linarith

lemma allBad_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N) {v0 t₀ : ℝ} {B : ℝ → ℝ} {C_pen c_pen : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : WindowTail P N v0 B t₀ C_pen c_pen)
    (w D : Time) (C₀ A z : ℝ) (J : ℕ)
    (ht₀ : 0 < t₀) (htD : t₀ ≤ (D : ℝ)) (hLJ : t₀ ≤ (dyLen D J : ℝ))
    (hCp : 0 < C_pen) (hKe : 2 ≤ c_pen * C₀) (hC₀ : 1 ≤ C₀) (hA : 1 ≤ A)
    (hq : 4 * Real.exp (-(c_pen * C₀)) < 1) :
    P.real (sqAllBadΩ (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D)) C₀ A v0 B z D J) ≤
      badTailConst C_pen c_pen C₀ * Real.exp (-((c_pen * C₀) * A)) := by
  have hD_pos : 0 < (D : ℝ) := lt_of_lt_of_le ht₀ htD
  have hcell : ∀ j m : ℕ, m < 2 ^ j → t₀ ≤ (dyLen D j : ℝ) →
      P.real (sqCellBadΩ (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D))
        C₀ A v0 B z D j m) ≤ levelCostBound C_pen c_pen C₀ A j := by
    intro j m hm htLj
    exact cell_bad_union_le hM hpos hmono hsqrt hIP w D C₀ A z j m hm ht₀ htLj
      hD_pos hCp hKe hC₀ hA
  have hlevel : ∀ j : ℕ, j ∈ Finset.range (J + 1) →
      P.real (sqLevelBadΩ (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D))
        C₀ A v0 B z D j) ≤
      ((2 ^ j : ℕ) : ℝ) * levelCostBound C_pen c_pen C₀ A j := by
    intro j hj
    have hjJ : j ≤ J := by simpa using hj
    have hLJ_le : (dyLen D J : ℝ) ≤ (dyLen D j : ℝ) := by
      rw [dyLen_coe, dyLen_coe]
      apply (div_le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) J)
        (pow_pos (by norm_num : (0 : ℝ) < 2) j)).mpr
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjJ) hD_pos.le
    have h1 : P.real (sqLevelBadΩ (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D))
        C₀ A v0 B z D j) ≤
        ∑ m ∈ Finset.range (2 ^ j), P.real (sqCellBadΩ
          (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D)) C₀ A v0 B z D j m) :=
      measureReal_biUnion_finset_le (μ := P) (Finset.range (2 ^ j)) _
    calc P.real (sqLevelBadΩ (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D))
          C₀ A v0 B z D j)
        ≤ ∑ m ∈ Finset.range (2 ^ j), P.real (sqCellBadΩ
            (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D)) C₀ A v0 B z D j m) := h1
      _ ≤ ∑ _m ∈ Finset.range (2 ^ j), levelCostBound C_pen c_pen C₀ A j := by
          apply Finset.sum_le_sum
          intro m hm
          exact hcell j m (by simpa using hm) (le_trans hLJ hLJ_le)
      _ = ((2 ^ j : ℕ) : ℝ) * levelCostBound C_pen c_pen C₀ A j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨Kexp, hKexp_def⟩ : ∃ x : ℝ, x = c_pen * C₀ := ⟨_, rfl⟩
  have hsummand : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) * levelCostBound C_pen c_pen C₀ A j =
      ((2 * C_pen) * Real.exp (-(Kexp * A))) * (4 * Real.exp (-Kexp)) ^ j := by
    intro j
    have h2nat : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_cast
    have h22 : (2 : ℝ) ^ j * (2 : ℝ) ^ j = (4 : ℝ) ^ j := by
      rw [← mul_pow, show (2 : ℝ) * 2 = 4 from by norm_num]
    have hexpA : Real.exp (-((c_pen * C₀) * (A + (j : ℝ)))) =
        Real.exp (-(Kexp * A)) * Real.exp (-(Kexp * (j : ℝ))) := by
      rw [← hKexp_def]
      rw [show -(Kexp * (A + (j : ℝ))) = -(Kexp * A) + -(Kexp * (j : ℝ)) from by ring,
        Real.exp_add]
    simp only [levelCostBound]
    rw [h2nat, hexpA, geomQ_pow_eq]
    rw [← h22]
    ring
  have houter1 : P.real (sqAllBadΩ (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D))
      C₀ A v0 B z D J) ≤
      ∑ j ∈ Finset.range (J + 1), ((2 ^ j : ℕ) : ℝ) * levelCostBound C_pen c_pen C₀ A j := by
    have h1 : P.real (sqAllBadΩ (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D))
        C₀ A v0 B z D J) ≤
        ∑ j ∈ Finset.range (J + 1), P.real (sqLevelBadΩ
          (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D)) C₀ A v0 B z D j) :=
      measureReal_biUnion_finset_le (μ := P) (Finset.range (J + 1)) _
    exact le_trans h1 (Finset.sum_le_sum (fun j hj => hlevel j hj))
  have houter2 : P.real (sqAllBadΩ (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D))
      C₀ A v0 B z D J) ≤
      ∑ j ∈ Finset.range (J + 1),
        ((2 * C_pen) * Real.exp (-(Kexp * A))) * (4 * Real.exp (-Kexp)) ^ j := by
    refine le_trans houter1 (le_of_eq (Finset.sum_congr rfl (fun j _ => hsummand j)))
  have hKpre0 : 0 ≤ (2 * C_pen) * Real.exp (-(Kexp * A)) :=
    mul_nonneg (mul_nonneg (by norm_num) hCp.le) (Real.exp_pos _).le
  have hq0 : 0 < 4 * Real.exp (-Kexp) := geomQ_pos Kexp
  have hq1 : 4 * Real.exp (-Kexp) < 1 := by
    rw [hKexp_def]
    exact hq
  calc P.real (sqAllBadΩ (fun ω : Ω => modSlab (N ω) PhysicalScale.M w (w + D)) C₀ A v0 B z D J)
      ≤ ∑ j ∈ Finset.range (J + 1),
          ((2 * C_pen) * Real.exp (-(Kexp * A))) * (4 * Real.exp (-Kexp)) ^ j := houter2
    _ = ((2 * C_pen) * Real.exp (-(Kexp * A))) *
          (∑ j ∈ Finset.range (J + 1), (4 * Real.exp (-Kexp)) ^ j) := by
        rw [← Finset.mul_sum]
    _ ≤ ((2 * C_pen) * Real.exp (-(Kexp * A))) * (1 - 4 * Real.exp (-Kexp))⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_partial_le hq0 hq1 J) hKpre0
    _ = badTailConst C_pen c_pen C₀ * Real.exp (-((c_pen * C₀) * A)) := by
        unfold badTailConst
        rw [hKexp_def]
        ring

end Modulus

end TetrominoDeposition.Sh.PhysicalScale
