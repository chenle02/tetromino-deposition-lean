/-
Le Chen. B09 pointwise E:tt-bins domination for one fixed good record and one modObjSet
element via grid route decomposition, K penalties and chain sum.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusBinsPerV
public import TetrominoDeposition.Cell.PhysicalModulusCutLocate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame PhysicalScaleRatio

namespace PhysicalModulus

def modBinsRowA (C_pen c_pen C₀ KZ θ : ℝ) : ℝ :=
  binsRowA (θ * (absC 2 / 2))
    (expMomentBound (zTailC C_pen c_pen C₀ KZ) (zTailc c_pen C₀ KZ) θ)

lemma sum_piece_U (qf : ℕ → ℤ) (m : ℕ) (v0 Bd d : ℝ) :
    (∑ p ∈ Finset.range m, (((qf p : ℤ) : ℝ) - d * v0) / Bd) =
      (((∑ p ∈ Finset.range m, qf p : ℤ) : ℝ) - (m : ℝ) * d * v0) / Bd := by
  have hconst : (∑ _p ∈ Finset.range m, d * v0) = (m : ℝ) * (d * v0) := by simp
  have hcast : (∑ p ∈ Finset.range m, ((qf p : ℤ) : ℝ)) =
      ((∑ p ∈ Finset.range m, qf p : ℤ) : ℝ) := by
    push_cast
    ring
  have hnum : (∑ p ∈ Finset.range m, (((qf p : ℤ) : ℝ) - d * v0)) =
      ((∑ p ∈ Finset.range m, qf p : ℤ) : ℝ) - (m : ℝ) * (d * v0) := by
    rw [Finset.sum_sub_distrib, hconst, hcast]
  rw [← Finset.sum_div, hnum]
  ring

lemma abs_sub_le_Ico_sum (pos : ℕ → ℝ) (i m : ℕ) (him : i ≤ m) :
    |pos i - pos m| ≤ ∑ j ∈ Finset.Ico i m, |pos j - pos (j + 1)| := by
  induction m with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      simp
  | succ m ih =>
      by_cases hle : i ≤ m
      · have hIH := ih hle
        obtain ⟨h1a, h1b⟩ := abs_le.mp (le_refl |pos i - pos m|)
        obtain ⟨h2a, h2b⟩ := abs_le.mp (le_refl |pos m - pos (m + 1)|)
        rw [Finset.sum_Ico_succ_top hle, abs_le]
        exact ⟨by linarith, by linarith⟩
      · have hi : i = m + 1 := by omega
        rw [hi]
        simp

lemma bins_pointwise_dom {n : Counts} {bm : Bits} {B : ℝ → ℝ}
    {v0 KZ C₀ t₀ θ : ℝ} (ht₀ : 0 < t₀) (hθ : 0 < θ)
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    {m : ℕ} (hm : 1 ≤ m) {w d Dtot : Time} (htd : t₀ ≤ (d : ℝ))
    (hDtot : (Dtot : ℝ) = (m : ℝ) * (d : ℝ)) {τ : ℝ} (hτ : 0 < τ)
    (htau : τ * (B (d : ℝ) / B (Dtot : ℝ)) ≤ absC 2 / 2) (z : ℝ)
    (hω : ∀ (p : ℕ) (k : ℤ),
      ∀ (cs : List ℤ) (x y q : ℤ),
        Route n (marks bm) (gridT w d p) y
          (Ioc (gridT w d p) (gridT w d p + d)) cs x q →
        |(y : ℝ) - zLab z ((B (d : ℝ)) ^ 2) k| ≤ (B (d : ℝ)) ^ 2 →
        ∀ (r : Time) (eb : Bool) (p_cut : ℤ),
          r ∈ Icc (gridT w d p) (gridT w d p + d) →
          modCutPos n (marks bm) (gridT w d p) (gridT w d p + d)
            cs x y q r eb p_cut →
          ((q : ℝ) - (d : ℝ) * v0) / B (d : ℝ) +
              absC 2 * (|(p_cut : ℝ) - (y : ℝ)| / (B (d : ℝ)) ^ 2) ≤
            zRecVal KZ C₀ v0 B (zLab z ((B (d : ℝ)) ^ 2) k) d (dyJ d t₀ ht₀)
              (modSlab n (marks bm) (gridT w d p) (gridT w d p + d)))
    {u : ℝ} (hu : u ∈ modObjSet n (marks bm) w Dtot v0 (B (Dtot : ℝ)) τ z) :
    ENNReal.ofReal (Real.exp ((θ / (B (d : ℝ) / B (Dtot : ℝ))) * u)) ≤
      ∑ prev ∈ firstLabelSet ((B (Dtot : ℝ)) ^ 2) ((B (d : ℝ)) ^ 2),
        ∑' v : Fin m → ℤ, (∏ j ∈ Finset.range m,
          binsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z ((B (d : ℝ)) ^ 2) (absC 2 / 2)
            (m - 1 - j) (pseq prev v j) (vfun v j)
            (modSlab n (marks bm) (gridT w d (m - 1 - j))
              (gridT w d (m - 1 - j + 1)))) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hDtot0 : (0 : ℝ) < (Dtot : ℝ) := by
    rw [hDtot]
    exact mul_pos (by linarith) hd0
  have hBd : 0 < B (d : ℝ) := hpos _ hd0
  have hBD : 0 < B (Dtot : ℝ) := hpos _ hDtot0
  set β := B (d : ℝ) / B (Dtot : ℝ) with hβdef
  have hβpos : 0 < β := div_pos hBd hBD
  set Wp := (B (d : ℝ)) ^ 2 with hWpdef
  have hWp0 : 0 < Wp := pow_pos hBd 2
  set W := (B (Dtot : ℝ)) ^ 2 with hWdef
  have hWm_ratio : W / Wp ≤ (m : ℝ) := by
    have hD_le : (d : ℝ) ≤ (Dtot : ℝ) := by
      rw [hDtot]
      have h1 := mul_le_mul_of_nonneg_right hmR hd0.le
      simpa only [one_mul] using h1
    have hdivDm : (Dtot : ℝ) / (d : ℝ) = (m : ℝ) :=
      (div_eq_iff (ne_of_gt hd0)).mpr hDtot
    rw [hWdef, hWpdef, ← hdivDm]
    exact b_sq_ratio_le hpos hsqrt hd0 hD_le

  have hu' : ∃ (x y q : ℤ) (cs : List ℤ) (r : Time) (e : Bool) (p : ℤ),
      Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q ∧
      |(y : ℝ) - z| ≤ (B (Dtot : ℝ)) ^ 2 ∧
      r ∈ Icc w (w + Dtot) ∧
      modCutPos n (marks bm) w (w + Dtot) cs x y q r e p ∧
      u = ((q : ℝ) - (Dtot : ℝ) * v0) / B (Dtot : ℝ) +
        τ * (|(p : ℝ) - (y : ℝ)| / (B (Dtot : ℝ)) ^ 2) := hu
  obtain ⟨x, y, q, cs, r_cut, eb, pJ, hRoute, hyz, hr_in, hmc, hu_eq⟩ := hu'
  obtain ⟨pos, qf, _hpos0, hposm, hproutes, hqsum, hpos_eq, hqf_eq⟩ :=
    grid_route_decomp (n := n) (bm := bm) hDtot hRoute
  have hTm : gridT w d m = w + Dtot := gridT_m_eq hDtot
  obtain ⟨r', hr'r, hOrd_r'⟩ : ∃ r' : Time, r' ∈ Icc w r_cut ∧
      modOrdCut n (marks bm) w (w + Dtot) cs x y q r' pJ :=
    modCutPos_ordCut hmc hr_in
  have hr'w : w ≤ r' := hr'r.1
  have hr'wD : r' ≤ w + Dtot := le_trans hr'r.2 hr_in.2
  have h0g : gridT w d 0 ≤ r' := by
    rw [gridT_zero]
    exact hr'w
  have hmg : r' ≤ gridT w d m := by
    rw [hTm]
    exact hr'wD
  obtain ⟨i₀, hi₀m, hi₀lo, hi₀hi⟩ := exists_iv_of_mono (m := m) (x := r')
    (gridT w d) (gridT_mono w d) (by omega : 0 < m) h0g hmg
  have hi₀_mem : i₀ ∈ Finset.range m := Finset.mem_range.mpr hi₀m
  have hw_a : w ≤ gridT w d i₀ := by
    have h0 := gridT_mono w d (Nat.zero_le i₀)
    rw [gridT_zero] at h0
    exact h0
  have hab : gridT w d i₀ ≤ gridT w d (i₀ + 1) := gridT_mono w d (by omega)
  have hb_wD : gridT w d (i₀ + 1) ≤ w + Dtot :=
    le_trans (gridT_mono w d (by omega : i₀ + 1 ≤ m)) (le_of_eq hTm)
  obtain ⟨cs_p, hR_cut0, hMOrd_cut0⟩ := piece_cut_modOrdCut hRoute hw_a hab hb_wD
    r' hi₀lo hi₀hi hOrd_r'
  have hpos_i : cutSite hRoute (gridT w d i₀) = pos i₀ := (congrFun hpos_eq i₀).symm
  have hpos_i1 : cutSite hRoute (gridT w d (i₀ + 1)) = pos (i₀ + 1) :=
    (congrFun hpos_eq (i₀ + 1)).symm
  have hqf_i : qf i₀ = cutLaterW hRoute (gridT w d i₀) -
      cutLaterW hRoute (gridT w d (i₀ + 1)) := congrFun hqf_eq i₀
  rw [hpos_i, hpos_i1, ← hqf_i] at hR_cut0 hMOrd_cut0
  have hR_cut : Route n (marks bm) (gridT w d i₀) (pos (i₀ + 1))
      (Ioc (gridT w d i₀) (gridT w d i₀ + d)) cs_p (pos i₀) (qf i₀) := by
    rw [gridT_succ]
    exact hR_cut0
  have hmc_cut : modCutPos n (marks bm) (gridT w d i₀) (gridT w d i₀ + d)
      cs_p (pos i₀) (pos (i₀ + 1)) (qf i₀) r' false pJ := by
    rw [gridT_succ]
    exact hMOrd_cut0
  have hr'_in : r' ∈ Icc (gridT w d i₀) (gridT w d i₀ + d) := by
    rw [gridT_succ]
    exact ⟨hi₀lo, hi₀hi⟩

  let L : ℕ → ℤ := fun i => binLabel z Wp ((pos i : ℝ))
  have hL_apply : ∀ i, L i = binLabel z Wp ((pos i : ℝ)) := fun _ => rfl
  have hL_spec : ∀ i : ℕ, 0 ≤ (pos i : ℝ) - zLab z Wp (L i) ∧
      (pos i : ℝ) - zLab z Wp (L i) < Wp := by
    intro i
    rw [hL_apply i]
    exact binLabel_spec hWp0
  let vvec : Fin m → ℤ := fun j => L (m - 1 - j.val)
  have hB_w : ∀ j, j < m → vfun vvec j = L (m - 1 - j) := by
    intro j hj
    calc vfun vvec j = vvec ⟨j, hj⟩ := vfun_lt vvec hj
      _ = L (m - 1 - j) := rfl
  have hA_w : ∀ j, j < m → pseq (L m) vvec j = L (m - j) := by
    intro j hj
    cases j with
    | zero =>
        calc pseq (L m) vvec 0 = L m := pseq_zero (L m) vvec
          _ = L (m - 0) := by rw [Nat.sub_zero]
    | succ i =>
        have hi : i < m := by omega
        calc pseq (L m) vvec (i + 1) = vfun vvec i := pseq_succ (L m) vvec i
          _ = L (m - 1 - i) := hB_w i hi
          _ = L (m - (i + 1)) := congrArg L (by omega)

  let U : ℕ → ℝ := fun p => ((qf p : ℝ) - (d : ℝ) * v0) / B (d : ℝ)
  let D : ℕ → ℝ := fun p => |(pos p : ℝ) - (pos (p + 1) : ℝ)| / Wp
  let Dcut : ℝ := |(pJ : ℝ) - (pos (i₀ + 1) : ℝ)| / Wp
  let Zj : ℕ → ℝ := fun p =>
    zRecVal KZ C₀ v0 B (zLab z Wp (L (p + 1))) d (dyJ d t₀ ht₀)
      (modSlab n (marks bm) (gridT w d p) (gridT w d (p + 1)))
  have hU_apply : ∀ p, U p = ((qf p : ℝ) - (d : ℝ) * v0) / B (d : ℝ) := fun _ => rfl
  have hD_apply : ∀ p, D p = |(pos p : ℝ) - (pos (p + 1) : ℝ)| / Wp := fun _ => rfl
  have hDcut_apply : Dcut = |(pJ : ℝ) - (pos (i₀ + 1) : ℝ)| / Wp := rfl
  have hZj_apply : ∀ p, Zj p =
      zRecVal KZ C₀ v0 B (zLab z Wp (L (p + 1))) d (dyJ d t₀ ht₀)
        (modSlab n (marks bm) (gridT w d p) (gridT w d (p + 1))) := fun _ => rfl
  have hD0 : ∀ j, 0 ≤ D j := fun j => div_nonneg (abs_nonneg _) hWp0.le
  have hDcut0 : 0 ≤ Dcut := div_nonneg (abs_nonneg _) hWp0.le
  have hyz_piece : ∀ p : ℕ, |(pos (p + 1) : ℝ) - zLab z Wp (L (p + 1))| ≤
      (B (d : ℝ)) ^ 2 := by
    intro p
    have h := binLabel_abs_le (z := z) (Wp := Wp) (y_pos := (pos (p + 1) : ℝ)) hWp0
    rw [← hL_apply (p + 1)] at h
    exact h

  have hIL : ∀ j, j < m → U j + absC 2 * D j ≤ Zj j := by
    intro j hj
    obtain ⟨cs_j, hrj⟩ := hproutes j hj
    have hrj' : Route n (marks bm) (gridT w d j) (pos (j + 1))
        (Ioc (gridT w d j) (gridT w d j + d)) cs_j (pos j) (qf j) := by
      rw [gridT_succ]
      exact hrj
    have hst_j : gridT w d j ≤ gridT w d j + d := le_add_of_nonneg_right bot_le
    have hmc_l : modCutPos n (marks bm) (gridT w d j) (gridT w d j + d)
        cs_j (pos j) (pos (j + 1)) (qf j) (gridT w d j) false (pos j) :=
      modCutPos_left_of_route hst_j hrj'
    have hR := hω j (L (j + 1)) cs_j (pos j) (pos (j + 1)) (qf j) hrj'
      (hyz_piece j) (gridT w d j) false (pos j) ⟨le_rfl, le_add_of_nonneg_right bot_le⟩ hmc_l
    simp only [gridT_succ] at hR
    change ((qf j : ℝ) - (d : ℝ) * v0) / B (d : ℝ) +
      absC 2 * (|(pos j : ℝ) - (pos (j + 1) : ℝ)| / Wp) ≤
      zRecVal KZ C₀ v0 B (zLab z Wp (L (j + 1))) d (dyJ d t₀ ht₀)
        (modSlab n (marks bm) (gridT w d j) (gridT w d (j + 1)))
    exact hR

  have hIC : U i₀ + absC 2 * Dcut ≤ Zj i₀ := by
    have hR := hω i₀ (L (i₀ + 1)) cs_p (pos i₀) (pos (i₀ + 1)) (qf i₀) hR_cut
      (hyz_piece i₀) r' false pJ hr'_in hmc_cut
    simp only [gridT_succ] at hR
    change ((qf i₀ : ℝ) - (d : ℝ) * v0) / B (d : ℝ) +
      absC 2 * (|(pJ : ℝ) - (pos (i₀ + 1) : ℝ)| / Wp) ≤
      zRecVal KZ C₀ v0 B (zLab z Wp (L (i₀ + 1))) d (dyJ d t₀ ht₀)
        (modSlab n (marks bm) (gridT w d i₀) (gridT w d (i₀ + 1)))
    exact hR

  let K : ℕ → ℝ := fun j => if j = i₀ then max (D j) Dcut else D j
  have hKi_eq : K i₀ = max (D i₀) Dcut := by
    change (if i₀ = i₀ then max (D i₀) Dcut else D i₀) = max (D i₀) Dcut
    exact ite_eq_left rfl
  have hKj_eq : ∀ j, j ≠ i₀ → K j = D j := by
    intro j hj
    change (if j = i₀ then max (D j) Dcut else D j) = D j
    exact ite_eq_right hj
  have hK0 : ∀ j, 0 ≤ K j := by
    intro j
    by_cases hj : j = i₀
    · rw [hj, hKi_eq]
      exact le_trans (hD0 i₀) (le_max_left _ _)
    · rw [hKj_eq j hj]
      exact hD0 j
  have hD_le_K : ∀ j, D j ≤ K j := by
    intro j
    by_cases hj : j = i₀
    · rw [hj, hKi_eq]
      exact le_max_left _ _
    · rw [hKj_eq j hj]
  have hUcK : ∀ j, j < m → U j + absC 2 * K j ≤ Zj j := by
    intro j hj
    by_cases hj0 : j = i₀
    · subst j
      rw [hKi_eq]
      rcases le_total (D i₀) Dcut with h | h
      · rw [max_eq_right h]
        exact hIC
      · rw [max_eq_left h]
        exact hIL i₀ hi₀m
    · rw [hKj_eq j hj0]
      exact hIL j hj
  have hsumU := sum_piece_K_ineq (c := absC 2)
    (absC_pos (by norm_num : (0 : ℝ) < 2)) hUcK
  have hDcut_le_Ki : Dcut ≤ K i₀ := by rw [hKi_eq]; exact le_max_right _ _
  have hKsum_split := Finset.add_sum_erase (Finset.range m) K hi₀_mem
  have hK_erase_le : (∑ j ∈ (Finset.range m).erase i₀, D j) ≤
      ∑ j ∈ (Finset.range m).erase i₀, K j :=
    Finset.sum_le_sum (fun j _ => hD_le_K j)
  have hKsum_ge : Dcut + ∑ j ∈ (Finset.range m).erase i₀, D j ≤
      ∑ j ∈ Finset.range m, K j := by
    have hadd := add_le_add hDcut_le_Ki hK_erase_le
    rw [hKsum_split] at hadd
    exact hadd

  have hposmR : (pos m : ℝ) = (y : ℝ) := by exact_mod_cast hposm
  let posR : ℕ → ℝ := fun j => (pos j : ℝ)
  have hposR_apply : ∀ j, posR j = (pos j : ℝ) := fun _ => rfl
  have htail : |(pos (i₀ + 1) : ℝ) - (y : ℝ)| ≤
      ∑ j ∈ Finset.Ico (i₀ + 1) m, |(pos j : ℝ) - (pos (j + 1) : ℝ)| := by
    simpa only [hposR_apply, hposmR] using
      abs_sub_le_Ico_sum posR (i₀ + 1) m (by omega : i₀ + 1 ≤ m)
  rw [← hposmR] at htail
  have htri_abs : |(pJ : ℝ) - (y : ℝ)| ≤
      |(pJ : ℝ) - (pos (i₀ + 1) : ℝ)| + |(pos (i₀ + 1) : ℝ) - (pos m : ℝ)| := by
    have hadd : (pJ : ℝ) - (y : ℝ) = ((pJ : ℝ) - (pos (i₀ + 1) : ℝ)) +
        ((pos (i₀ + 1) : ℝ) - (y : ℝ)) := by ring
    calc |(pJ : ℝ) - (y : ℝ)| =
        |((pJ : ℝ) - (pos (i₀ + 1) : ℝ)) + ((pos (i₀ + 1) : ℝ) - (y : ℝ))| :=
        congrArg abs hadd
      _ ≤ |(pJ : ℝ) - (pos (i₀ + 1) : ℝ)| + |(pos (i₀ + 1) : ℝ) - (y : ℝ)| :=
        abs_add_le _ _
      _ = |(pJ : ℝ) - (pos (i₀ + 1) : ℝ)| + |(pos (i₀ + 1) : ℝ) - (pos m : ℝ)| := by
        rw [hposmR]
  have hIco_sub : Finset.Ico (i₀ + 1) m ⊆ (Finset.range m).erase i₀ := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  have hIco_le : (∑ j ∈ Finset.Ico (i₀ + 1) m,
      |(pos j : ℝ) - (pos (j + 1) : ℝ)|) ≤
      ∑ j ∈ (Finset.range m).erase i₀, |(pos j : ℝ) - (pos (j + 1) : ℝ)| :=
    Finset.sum_le_sum_of_subset_of_nonneg hIco_sub (fun j _ _ => abs_nonneg _)
  have hnum_le : |(pJ : ℝ) - (y : ℝ)| ≤
      |(pJ : ℝ) - (pos (i₀ + 1) : ℝ)| +
        ∑ j ∈ (Finset.range m).erase i₀, |(pos j : ℝ) - (pos (j + 1) : ℝ)| :=
    le_trans htri_abs (add_le_add le_rfl (le_trans htail hIco_le))
  have hnum_wp := div_le_div_of_le_num hWp0 hnum_le
  have hR_wp : |(pJ : ℝ) - (y : ℝ)| / Wp ≤ ∑ j ∈ Finset.range m, K j := by
    have heq : (|(pJ : ℝ) - (pos (i₀ + 1) : ℝ)| +
        ∑ j ∈ (Finset.range m).erase i₀, |(pos j : ℝ) - (pos (j + 1) : ℝ)|) / Wp =
        Dcut + ∑ j ∈ (Finset.range m).erase i₀, D j := by
      simp only [hD_apply, hDcut_apply, add_div, Finset.sum_div]
    rw [heq] at hnum_wp
    exact le_trans hnum_wp hKsum_ge

  let Pprod : ℤ → (Fin m → ℤ) → ℝ≥0∞ := fun prev v =>
    ∏ j ∈ Finset.range m,
      binsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z Wp (absC 2 / 2) (m - 1 - j)
        (pseq prev v j) (vfun v j)
        (modSlab n (marks bm) (gridT w d (m - 1 - j))
          (gridT w d (m - 1 - j + 1)))

  have hPsum_ref : (∑ j ∈ Finset.range m, K (m - 1 - j)) =
      ∑ p ∈ Finset.range m, K p := Finset.sum_range_reflect K m
  have hU_chain_ref : (∑ j ∈ Finset.range m, U (m - 1 - j)) =
      ∑ p ∈ Finset.range m, U p := Finset.sum_range_reflect U m
  have hZ_chain_ref : (∑ j ∈ Finset.range m, Zj (m - 1 - j)) =
      ∑ p ∈ Finset.range m, Zj p := Finset.sum_range_reflect Zj m

  have hU_global_eq : ((q : ℝ) - (Dtot : ℝ) * v0) / B (Dtot : ℝ) =
      β * (∑ p ∈ Finset.range m, U p) := by
    have hUS := sum_piece_U qf m v0 (B (d : ℝ)) (d : ℝ)
    have hUSU : (∑ p ∈ Finset.range m, U p) =
        (((∑ p ∈ Finset.range m, qf p : ℤ) : ℝ) - (m : ℝ) * (d : ℝ) * v0) / B (d : ℝ) := by
      rw [show (∑ p ∈ Finset.range m, U p) = (∑ p ∈ Finset.range m,
        (((qf p : ℤ) : ℝ) - (d : ℝ) * v0) / B (d : ℝ)) from by simp only [hU_apply]]
      exact hUS
    rw [hqsum] at hUSU
    rw [hUSU, hβdef]
    field_simp [ne_of_gt hBd, ne_of_gt hBD]
    rw [hDtot]
    ring

  have hR_bound : (|(pJ : ℝ) - (y : ℝ)| / (B (Dtot : ℝ)) ^ 2) ≤
      β ^ 2 * ((∑ j ∈ Finset.range m, K (m - 1 - j)) + 0) := by
    have hR_eq : (|(pJ : ℝ) - (y : ℝ)| / (B (Dtot : ℝ)) ^ 2) =
        β ^ 2 * (|(pJ : ℝ) - (y : ℝ)| / Wp) := by
      rw [hWpdef, hβdef]
      field_simp [ne_of_gt hBD, ne_of_gt hBd]
    rw [hPsum_ref, add_zero, hR_eq]
    exact mul_le_mul_of_nonneg_left hR_wp (pow_nonneg hβpos.le 2)

  have hsum_chain : (∑ j ∈ Finset.range m, U (m - 1 - j)) +
      absC 2 * (∑ j ∈ Finset.range m, K (m - 1 - j)) ≤
      ∑ j ∈ Finset.range m, Zj (m - 1 - j) := by
    rw [hU_chain_ref, hPsum_ref, hZ_chain_ref]
    exact hsumU

  have hQj_le : ∀ j, j < m →
      gapVal (pseq (L m) vvec j) (vfun vvec j) ≤ K (m - 1 - j) := by
    intro j hj
    have hgap := gapVal_le_of_offsets hWp0 (u := (pos (m - j) : ℝ))
      (v := (pos (m - 1 - j) : ℝ)) (a := L (m - j)) (b := L (m - 1 - j))
      (hL_spec (m - j)).1 (hL_spec (m - j)).2
      (hL_spec (m - 1 - j)).1 (hL_spec (m - 1 - j)).2
    rw [hA_w j hj, hB_w j hj]
    have hgap' : gapVal (L (m - j)) (L (m - 1 - j)) ≤ D (m - 1 - j) := by
      rw [hD_apply (m - 1 - j)]
      rw [show m - 1 - j + 1 = m - j by omega]
      simpa only [abs_sub_comm] using hgap
    exact le_trans hgap' (hD_le_K (m - 1 - j))

  have hQP : (∑ j ∈ Finset.range m, gapVal (pseq (L m) vvec j) (vfun vvec j)) ≤
      ∑ j ∈ Finset.range m, K (m - 1 - j) :=
    Finset.sum_le_sum (fun j hj => hQj_le j (Finset.mem_range.mp hj))
  have hPS0 : (0 : ℝ) ≤ ∑ j ∈ Finset.range m, K (m - 1 - j) :=
    Finset.sum_nonneg (fun j _ => hK0 (m - 1 - j))

  have hexp := bins_exponent_sum_le2 (m := m)
    (Uf := ((q : ℝ) - (Dtot : ℝ) * v0) / B (Dtot : ℝ))
    (R := |(pJ : ℝ) - (y : ℝ)| / (B (Dtot : ℝ)) ^ 2) (u := u) (β := β) (τ := τ)
    (c := absC 2) (θ := θ) (K := 0)
    (Z := fun j => Zj (m - 1 - j)) (U := fun j => U (m - 1 - j))
    (P := fun j => K (m - 1 - j))
    (Q := fun j => gapVal (pseq (L m) vvec j) (vfun vvec j))
    hβpos hτ (absC_pos (by norm_num : (0 : ℝ) < 2)) hθ (by norm_num : (0 : ℝ) ≤ 0)
    hPS0 hu_eq (hU_global_eq.trans (congrArg (fun x : ℝ => β * x) hU_chain_ref.symm)) hR_bound htau hsum_chain hQP
  simp only [mul_zero, add_zero] at hexp

  have hexp_real : Real.exp ((θ / β) * u) ≤
      ∏ j ∈ Finset.range m, Real.exp (θ * Zj (m - 1 - j) -
        (θ * absC 2 / 2) * gapVal (pseq (L m) vvec j) (vfun vvec j)) :=
    le_trans (Real.exp_le_exp.mpr hexp) (le_of_eq (Real.exp_sum _ _))
  have hof := ENNReal.ofReal_le_ofReal hexp_real
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)] at hof

  have hfac_prod : (∏ j ∈ Finset.range m, ENNReal.ofReal (Real.exp
      (θ * Zj (m - 1 - j) - (θ * absC 2 / 2) * gapVal (pseq (L m) vvec j) (vfun vvec j)))) =
      Pprod (L m) vvec := by
    change _ = ∏ j ∈ Finset.range m,
      binsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z Wp (absC 2 / 2) (m - 1 - j)
        (pseq (L m) vvec j) (vfun vvec j)
        (modSlab n (marks bm) (gridT w d (m - 1 - j)) (gridT w d (m - 1 - j + 1)))
    apply Finset.prod_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hZ_eq : zRecVal KZ C₀ v0 B (zLab z Wp (pseq (L m) vvec j)) d
        (dyJ d t₀ ht₀) (modSlab n (marks bm) (gridT w d (m - 1 - j))
          (gridT w d (m - 1 - j + 1))) =
        Zj (m - 1 - j) := by
      rw [hZj_apply (m - 1 - j)]
      apply congrArg (fun cc : ℝ => zRecVal KZ C₀ v0 B cc d (dyJ d t₀ ht₀)
        (modSlab n (marks bm) (gridT w d (m - 1 - j))
          (gridT w d (m - 1 - j + 1))))
      exact congrArg (zLab z Wp)
        ((hA_w j hjm).trans (congrArg L (by omega : m - j = m - 1 - j + 1)))
    unfold binsFactorG binsFactor modZFun
    rw [hZ_eq]
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    ring

  have hterm_le : ENNReal.ofReal (Real.exp ((θ / β) * u)) ≤ Pprod (L m) vvec :=
    le_trans hof (le_of_eq hfac_prod)
  have hprev_mem : L m ∈ firstLabelSet W Wp := by
    have hkabs := binLabel_abs_le (z := z) (Wp := Wp) (y_pos := (pos m : ℝ)) hWp0
    rw [← hL_apply m] at hkabs
    have hyzW : |(pos m : ℝ) - z| ≤ W := by
      rw [hposmR]
      exact hyz
    have hcent : |zLab z Wp (L m) - z| ≤ W + Wp := by
      obtain ⟨hk1, hk2⟩ := abs_le.mp hkabs
      obtain ⟨hy1, hy2⟩ := abs_le.mp hyzW
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hkw : |(L m : ℝ)| * Wp ≤ W + Wp := by
      have heq : zLab z Wp (L m) - z = ((L m : ℝ)) * Wp := by
        unfold zLab
        ring
      rw [heq, abs_mul, abs_of_pos hWp0] at hcent
      exact hcent
    have hsumk : |(L m : ℝ)| ≤ (W + Wp) / Wp :=
      (le_div_iff₀ hWp0).mpr hkw
    have heqdiv : (W + Wp) / Wp = W / Wp + 1 := by
      rw [add_div, div_self (ne_of_gt hWp0)]
    have hk : |(L m : ℝ)| ≤ W / Wp + 1 := by
      rw [← heqdiv]
      exact hsumk
    exact mem_firstLabelSet hWp0 hk

  show ENNReal.ofReal (Real.exp ((θ / β) * u)) ≤
    ∑ prev ∈ firstLabelSet W Wp, ∑' v : Fin m → ℤ, Pprod prev v
  refine le_trans hterm_le ?_
  have h1 : Pprod (L m) vvec ≤ ∑' v : Fin m → ℤ, Pprod (L m) v :=
    le_tsum (fun v => Pprod (L m) v) vvec
  have h2 : (∑' v : Fin m → ℤ, Pprod (L m) v) ≤
      ∑ prev ∈ firstLabelSet W Wp, ∑' v : Fin m → ℤ, Pprod prev v :=
    Finset.single_le_sum (f := fun prev => ∑' v : Fin m → ℤ, Pprod prev v)
      (fun i _ => zero_le) hprev_mem
  exact le_trans h1 h2

end PhysicalModulus

end TetrominoDeposition.Cell
