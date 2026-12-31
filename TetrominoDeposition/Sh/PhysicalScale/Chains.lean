/-
Le Chen. II, Chapter 20. Adapted from Cell.PhysicalModulus modules Pieces PieceBound
PathSum for the length reward.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Cuts
public import TetrominoDeposition.Sh.PhysicalScale.Levels

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell Endgame
open Cell.PhysicalModulus Cell.PhysicalScaleRatio

inductive sqPieceChain (n : Counts) (b : Marks) :
    List PieceData → Time → ℤ → Time → ℤ → ℤ → Prop
  | nil {s : Time} {x : ℤ} : sqPieceChain n b [] s x s x 0
  | cons {p : PieceData} {ps : List PieceData} {s t : Time} {x y q' : ℤ}
      (hu : p.u = s) (hx : p.xin = x)
      (hr : word n b p.u p.yout (Ioc p.u p.v) p.l p.xin p.d)
      (ht : sqPieceChain n b ps p.v p.yout t y q') :
      sqPieceChain n b (p :: ps) s x t y (p.d + q')

lemma sqPieceChain_time_bounds {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : sqPieceChain n b ps s x t y q)
    (hmono : ∀ p ∈ ps, p.u ≤ p.v) : ∀ p ∈ ps, s ≤ p.u ∧ p.v ≤ t := by
  revert hmono
  induction h with
  | @nil _s _x =>
      intro _hmono p hp
      simp at hp
  | @cons pc ps s t _x _y _q' hu _hx _hr _ht ih =>
      intro hmono p hp
      have hih : ∀ r ∈ ps, pc.v ≤ r.u ∧ r.v ≤ t :=
        fun r hr' => ih (fun z hz => hmono z (by simp [hz])) r hr'
      rcases List.mem_cons.mp hp with rfl | hp'
      · constructor
        · exact le_of_eq hu.symm
        · cases ps with
          | nil =>
              cases _ht with
              | nil => exact le_rfl
          | cons pc2 _ps2 =>
              have hb := hih pc2 (by simp)
              have h2u : pc2.u ≤ pc2.v := hmono pc2 (by simp)
              exact le_trans hb.1 (le_trans h2u hb.2)
      · have hs_pc : s ≤ pc.v := by
          rw [← hu]
          exact hmono pc (by simp)
        have hb := hih p hp'
        exact ⟨le_trans hs_pc hb.1, hb.2⟩

lemma sqPieceChain_sum_ineq {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : sqPieceChain n b ps s x t y q) (v0 : ℝ)
    (D E : PieceData → ℝ)
    (hdE : ∀ p ∈ ps,
      (p.d : ℝ) - ((p.v : ℝ) - (p.u : ℝ)) * v0 + D p ≤ E p) :
    ((q : ℝ) - ((t : ℝ) - (s : ℝ)) * v0 + (ps.map D).sum ≤ (ps.map E).sum) := by
  revert hdE
  induction h with
  | @nil _s _x =>
      intro _hdE
      simp
  | @cons p ps _s _t _x _y _q' _hu _hx _hr _ht ih =>
      intro hdE
      have hhead := hdE p (by simp)
      have htail := ih (fun r hr' => hdE r (by simp [hr']))
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rw [← _hu]
      linarith

lemma sqPieceChain_abs_disp {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : sqPieceChain n b ps s x t y q) :
    |(y : ℝ) - (x : ℝ)| ≤
      (ps.map (fun p => |(p.xin : ℝ) - (p.yout : ℝ)|)).sum := by
  induction h with
  | @nil _s _x =>
      simp
  | @cons p _ps _s _t x y _q' _hu hx _hr _ht ih =>
      have hxr : (p.xin : ℝ) = (x : ℝ) := by exact_mod_cast hx
      have htri : |(y : ℝ) - (x : ℝ)| ≤
          |(y : ℝ) - (p.yout : ℝ)| + |(p.yout : ℝ) - (x : ℝ)| := by
        have heq : (y : ℝ) - (x : ℝ) =
            ((y : ℝ) - (p.yout : ℝ)) + ((p.yout : ℝ) - (x : ℝ)) := by ring
        rw [heq]
        exact abs_add_le _ _
      have habs : |(p.yout : ℝ) - (x : ℝ)| =
          |(p.xin : ℝ) - (p.yout : ℝ)| := by
        rw [← hxr]
        exact abs_sub_comm _ _
      simp only [List.map_cons, List.sum_cons]
      linarith

lemma sqBuild_pieceChain {n : Counts} {b : Marks}
    (tmpls : List PieceData)
    {s t : Time} {cs : List ℤ} {x y q : ℤ}
    (h : word n b s y (Ioc s t) cs x q)
    (hcov : TimesCover (tmpls.map (fun p => (p.u, p.v))) s t)
    (hiv : ∀ p ∈ tmpls, p.u ≤ p.v) :
    ∃ ps : List PieceData, sqPieceChain n b ps s x t y q ∧
      List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) ps =
        List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) tmpls := by
  induction tmpls generalizing s x cs q with
  | nil =>
      simp only [List.map_nil] at hcov
      change s = t at hcov
      subst t
      have hne : (Ioc s s : Set Time) = ∅ := by simp
      obtain ⟨_hcs0, hx0, hq0⟩ := sqRoute_empty_window hne h
      subst y
      subst q
      exact ⟨[], sqPieceChain.nil, rfl⟩
  | cons tv tl ih =>
      simp only [List.map_cons] at hcov
      change tv.u = s ∧ TimesCover (tl.map (fun p => (p.u, p.v))) tv.v t at hcov
      obtain ⟨hu1, htl⟩ := hcov
      have hiv_tail : ∀ p ∈ tl, p.u ≤ p.v := fun p hp => hiv p (by simp [hp])
      have hiv_pair_tl : ∀ iv ∈ tl.map (fun p => (p.u, p.v)), iv.1 ≤ iv.2 := by
        intro iv hiv'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hiv'
        exact hiv p (by simp [hp])
      have hv1_le : tv.v ≤ t := (timesCover_bounds htl hiv_pair_tl).1
      have hs_v1 : s ≤ tv.v := by
        rw [← hu1]
        exact hiv tv (by simp)
      obtain ⟨z, l, e, a, d, hl, he, hcs, hq⟩ := split_word hs_v1 hv1_le h
      subst cs
      subst q
      obtain ⟨ps_tail, hchain_tl, hmap⟩ := ih hl htl hiv_tail
      let p0 : PieceData := { tv with xin := x, yout := z, d := a, l := e }
      have he' : word n b tv.u z (Ioc tv.u tv.v) e x a := by
        rw [hu1]
        exact he
      have hp0u : p0.u = s := hu1
      have hp0x : p0.xin = x := rfl
      have hp0f : (p0.u, p0.v, p0.U, p0.V, p0.j, p0.isPart) = (tv.u, tv.v, tv.U, tv.V, tv.j, tv.isPart) := rfl
      refine ⟨p0 :: ps_tail, ?_, ?_⟩
      · exact sqPieceChain.cons hp0u hp0x he' hchain_tl
      · simp only [List.map_cons, hmap, hp0f]

lemma sqPiece_bound_of_enclosing {n : Counts} {b : Marks} (hn : good n)
    {U u v V : Time} (hUu : U ≤ u) (huv : u ≤ v) (hvV : v ≤ V)
    {v0 B_L pen z_c extra : ℝ} {X Y d_k : ℤ} {l_piece : List ℤ}
    (hpen : sqPenWinPred n b v0 B_L pen U V z_c)
    (hy : |(Y : ℝ) - z_c| ≤ B_L ^ 2)
    (hsub : word n b u Y (Ioc u v) l_piece X d_k)
    (hloss : ((V : ℝ) - (U : ℝ)) * v0 - ((v : ℝ) - (u : ℝ)) * v0 ≤ extra) :
    (d_k : ℝ) - ((v : ℝ) - (u : ℝ)) * v0 +
        |(X : ℝ) - (Y : ℝ)| / (2 * B_L) ≤ pen * B_L + extra := by
  obtain ⟨csL, qL, hLroute, hqL⟩ :=
    waiting hn b U u X
  obtain ⟨csR, qR, hRroute, hqR⟩ :=
    waiting hn b v V Y
  have hstep1 : word n b u Y (Ioc u V) (csR ++ l_piece) X (d_k + qR) :=
    join_word huv hvV hRroute hsub
  have huV : u ≤ V := le_trans huv hvV
  have hstep2 : word n b U Y (Ioc U V) ((csR ++ l_piece) ++ csL) X
      (qL + (d_k + qR)) :=
    join_word hUu huV hstep1 hLroute
  have hq_full : (qL + (d_k + qR)) ∈ prices n b U V X Y := by
    exact ⟨_, hstep2⟩
  unfold sqPenWinPred at hpen
  have hp := hpen X Y (qL + (d_k + qR)) hy hq_full
  have hqd : (d_k : ℝ) ≤ ((qL + (d_k + qR) : ℤ) : ℝ) := by
    have h1 : d_k ≤ qL + (d_k + qR) := by omega
    exact_mod_cast h1
  push_cast at hp hqd
  linarith

lemma sqModCutPos_ordCut {n : Counts} {b : Marks} {s t : Time} {cs : List ℤ}
    {x y q p : ℤ} {r : Time} {e : Bool}
    (hmc : sqModCutPos n b s t cs x y q r e p) (hr : r ∈ Icc s t) :
    ∃ r' : Time, r' ∈ Icc s r ∧ sqModOrdCut n b s t cs x y q r' p := by
  cases e with
  | false => exact ⟨r, ⟨hr.1, le_rfl⟩, hmc⟩
  | true =>
      rcases sqModCutPos_true_cases hmc with ⟨hrs, ho⟩ | ⟨r₀, hs₀, hr₀r, hev⟩
      · subst r
        exact ⟨s, ⟨le_rfl, le_rfl⟩, ho⟩
      · exact ⟨r₀, ⟨hs₀, le_of_lt hr₀r⟩, hev r₀ le_rfl hr₀r hs₀⟩

lemma sqModCutPos_near_ordCut {n : Counts} {b : Marks} {s t : Time} {cs : List ℤ}
    {x y q p : ℤ} {r : Time} {e : Bool}
    (hmc : sqModCutPos n b s t cs x y q r e p) (hr : r ∈ Icc s t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r' : Time, r' ∈ Icc s r ∧ 0 ≤ (r : ℝ) - (r' : ℝ) ∧
      (r : ℝ) - (r' : ℝ) ≤ δ ∧ sqModOrdCut n b s t cs x y q r' p := by
  cases e with
  | false =>
      exact ⟨r, ⟨hr.1, le_rfl⟩, by simp, by linarith, hmc⟩
  | true =>
      rcases sqModCutPos_true_cases hmc with ⟨hrs, ho⟩ | ⟨r₀, hs₀, hr₀r, hev⟩
      · subst r
        exact ⟨s, ⟨le_rfl, le_rfl⟩, by simp, by linarith, ho⟩
      · have hr₀rr : (r₀ : ℝ) < (r : ℝ) := by exact_mod_cast hr₀r
        have hcval_lt : max (r₀ : ℝ) ((r : ℝ) - δ) < (r : ℝ) :=
          max_lt_iff.mpr ⟨hr₀rr, by linarith⟩
        let c : Time := ⟨max (r₀ : ℝ) ((r : ℝ) - δ), by
          have h0 : (0 : ℝ) ≤ (r₀ : ℝ) := by positivity
          exact le_trans h0 (le_max_left _ _)⟩
        have hc_coe : (c : ℝ) = max (r₀ : ℝ) ((r : ℝ) - δ) := rfl
        have hcr : c < r := by
          have h1 : (c : ℝ) < (r : ℝ) := by rw [hc_coe]; exact hcval_lt
          exact_mod_cast h1
        have hr₀c : r₀ ≤ c := by
          have h1 : (r₀ : ℝ) ≤ (c : ℝ) := by
            rw [hc_coe]; exact le_max_left _ _
          exact_mod_cast h1
        obtain ⟨r', hcr', hrr'⟩ := exists_between hcr
        have hr₀r' : r₀ ≤ r' := le_trans hr₀c (le_of_lt hcr')
        have hsr' : s ≤ r' := le_trans hs₀ hr₀r'
        have hr'r : r' ≤ r := le_of_lt hrr'
        refine ⟨r', ⟨hsr', hr'r⟩, ?_, ?_, hev r' hr₀r' hrr' hsr'⟩
        · have h1 : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'r
          linarith
        · have h1 : (c : ℝ) < (r' : ℝ) := by exact_mod_cast hcr'
          rw [hc_coe] at h1
          have h2 : (r : ℝ) - δ < (r' : ℝ) :=
            lt_of_le_of_lt (le_max_right _ _) h1
          linarith

lemma sqPieceChain_mem_route {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : sqPieceChain n b ps s x t y q)
    {p : PieceData} (hp : p ∈ ps) :
    word n b p.u p.yout (Ioc p.u p.v) p.l p.xin p.d := by
  induction h with
  | nil => simp at hp
  | cons _hu _hx hr _ht ih =>
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hr
      · exact ih hp'

lemma sqPiece_good_bound_for {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    {v0 t₀ : ℝ} {B : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (k : ℕ) (z : ℝ) (J : ℕ) (p : PieceData)
    (hgood : modSlab n b w (w + D) ∈ sqGoodLevelSet C₀ v0 B z D J (k + 1))
    (ht₀ : 0 < t₀) (htLJ : t₀ ≤ (dyLen D J : ℝ)) (hD_pos : 0 < (D : ℝ))
    (hpart : PartSpec w D J p)
    (hproute : word n b p.u p.yout (Ioc p.u p.v) p.l p.xin p.d)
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
  have hpenRec := sqPenWinPred_of_goodLevel hn b w D C₀ k v0 B z J p.j m hgood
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
        have hbase := sqPiece_bound_of_enclosing hn hpart.in_enc.1 hpart.uv_le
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
        have hbase := sqPiece_bound_of_enclosing hn hpart.in_enc.1 hpart.uv_le
          hpart.in_enc.2 hpenRec hy hproute hlossT
        simpa [hp_bool] using hbase
  · exact hpen_le_level

lemma sqPieceChain_yout_le_total {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : sqPieceChain n b ps s x t y q)
    {p : PieceData} (hp : p ∈ ps) :
    |(p.yout : ℝ) - (y : ℝ)| ≤
      (ps.map (fun q' => |(q'.xin : ℝ) - (q'.yout : ℝ)|)).sum := by
  induction h with
  | @nil _s _x => simp at hp
  | @cons pc ps _s _t _x y _q' _hu _hx _hr ht ih =>
      have htail_disp := sqPieceChain_abs_disp ht
      have hhead_nonneg : 0 ≤ |(pc.xin : ℝ) - (pc.yout : ℝ)| := abs_nonneg _
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [abs_sub_comm]
        linarith
      · have hih := ih hp'
        linarith

end TetrominoDeposition.Sh.PhysicalScale
