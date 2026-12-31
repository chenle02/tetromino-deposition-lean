/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofPieces.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Travel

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

def cutPairPred (n : Counts) (w Dtot : Time) (cs : List ℤ)
    (x y q : ℤ) (r : Time) (pd : ℤ × ℤ) : Prop :=
  r ∈ Icc w (w + Dtot) →
  ∃ (l es : List ℤ) (dA : ℤ),
    word n PhysicalScale.M r y (Ioc r (w + Dtot)) l pd.1 pd.2 ∧
    word n PhysicalScale.M w pd.1 (Ioc w r) es x dA ∧
    cs = l ++ es ∧ q = dA + pd.2

lemma cutPairPred_exists {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q) (r : Time) :
    ∃ pd, cutPairPred n w Dtot cs x y q r pd := by
  by_cases hr : r ∈ Icc w (w + Dtot)
  · obtain ⟨p, ho⟩ := sqModOrdCut_of_route hr.1 hr.2 h
    obtain ⟨l, es, dB, dA, hl, he, hcs, hq⟩ := ho
    exact ⟨(p, dB), fun _ => ⟨l, es, dA, hl, he, hcs, hq⟩⟩
  · exact ⟨(0, 0), fun hc => (hr hc).elim⟩

noncomputable def cutPair {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q) (r : Time) : ℤ × ℤ :=
  Classical.choose (cutPairPred_exists h r)

noncomputable def cutSite {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q) (r : Time) : ℤ :=
  (cutPair h r).1

noncomputable def cutLaterW {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q) (r : Time) : ℤ :=
  (cutPair h r).2

lemma cutPair_routes {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q)
    {r : Time} (hr : r ∈ Icc w (w + Dtot)) :
    ∃ (l es : List ℤ) (dA : ℤ),
      word n PhysicalScale.M r y (Ioc r (w + Dtot)) l (cutSite h r) (cutLaterW h r) ∧
      word n PhysicalScale.M w (cutSite h r) (Ioc w r) es x dA ∧
      cs = l ++ es ∧ q = dA + cutLaterW h r := by
  have hs := Classical.choose_spec (cutPairPred_exists h r)
  exact hs hr

lemma cutPair_eq_of_routes {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q)
    {r : Time} (hr : r ∈ Icc w (w + Dtot)) {l es : List ℤ} {dB p : ℤ}
    (hl : word n PhysicalScale.M r y (Ioc r (w + Dtot)) l p dB)
    (hcs : cs = l ++ es) :
    cutSite h r = p ∧ cutLaterW h r = dB := by
  obtain ⟨l₀, es₀, dA₀, hl₀, _he₀, hcs₀, _hq₀⟩ := cutPair_routes h hr
  exact prefix_agree hl₀ hl (hcs₀.symm.trans hcs)

lemma cutPair_site_of_modOrdCut {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q)
    {r : Time} (hr : r ∈ Icc w (w + Dtot)) {p : ℤ}
    (hOrd : sqModOrdCut n PhysicalScale.M w (w + Dtot) cs x y q r p) :
    cutSite h r = p := by
  obtain ⟨l, es, dB, _dA, hl, _he, hcs, _hq⟩ := hOrd
  exact (cutPair_eq_of_routes h hr hl hcs).1

lemma cutPair_site_left {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q) :
    cutSite h w = x := by
  have hmem : w ∈ Icc w (w + Dtot) := ⟨le_rfl, le_add_of_nonneg_right bot_le⟩
  obtain ⟨l, es, dA, hl, he, hcs, hq⟩ := cutPair_routes h hmem
  have hOrd : sqModOrdCut n PhysicalScale.M w (w + Dtot) cs x y q w (cutSite h w) :=
    ⟨l, es, _, _, hl, he, hcs, hq⟩
  exact sqModOrdCut_at_left hOrd

lemma cutPair_site_right {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q) :
    cutSite h (w + Dtot) = y := by
  have hmem : (w + Dtot) ∈ Icc w (w + Dtot) :=
    ⟨le_add_of_nonneg_right bot_le, le_rfl⟩
  obtain ⟨l, es, dA, hl, he, hcs, hq⟩ := cutPair_routes h hmem
  have hOrd : sqModOrdCut n PhysicalScale.M w (w + Dtot) cs x y q (w + Dtot)
      (cutSite h (w + Dtot)) := ⟨l, es, _, _, hl, he, hcs, hq⟩
  exact sqModOrdCut_at_right hOrd

lemma cutPair_laterW_left {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q) :
    cutLaterW h w = q := by
  have hmem : w ∈ Icc w (w + Dtot) := ⟨le_rfl, le_add_of_nonneg_right bot_le⟩
  obtain ⟨l, es, dA, _hl, he, _hcs, hq⟩ := cutPair_routes h hmem
  have hne : (Ioc w w : Set Time) = ∅ := by simp
  have hw0 := (sqRoute_empty_window hne he).2.2
  omega

lemma cutPair_laterW_right {n : Counts} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q) :
    cutLaterW h (w + Dtot) = 0 := by
  have hmem : (w + Dtot) ∈ Icc w (w + Dtot) :=
    ⟨le_add_of_nonneg_right bot_le, le_rfl⟩
  obtain ⟨l, es, dA, hl, _he, _hcs, _hq⟩ := cutPair_routes h hmem
  have hne : (Ioc (w + Dtot) (w + Dtot) : Set Time) = ∅ := by simp
  exact (sqRoute_empty_window hne hl).2.2
lemma grid_route_decomp {n : Counts} {w d Dtot : Time} {m : ℕ}
    (hDtot : (Dtot : ℝ) = (m : ℝ) * (d : ℝ))
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q) :
    ∃ (pos qf : ℕ → ℤ),
      pos 0 = x ∧ pos m = y ∧
      (∀ j : ℕ, j < m → ∃ cs_j : List ℤ,
        word n PhysicalScale.M (gridT w d j) (pos (j + 1))
          (Ioc (gridT w d j) (gridT w d (j + 1))) cs_j (pos j) (qf j)) ∧
      (∑ j ∈ Finset.range m, qf j) = q ∧
      pos = (fun j => cutSite h (gridT w d j)) ∧
      qf = (fun j => cutLaterW h (gridT w d j) - cutLaterW h (gridT w d (j + 1))) := by
  have hTm : gridT w d m = w + Dtot := gridT_m_eq hDtot
  refine ⟨fun j => cutSite h (gridT w d j),
    fun j => cutLaterW h (gridT w d j) - cutLaterW h (gridT w d (j + 1)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have h0 : gridT w d 0 = w := gridT_zero w d
    rw [h0]
    exact cutPair_site_left h
  · dsimp only
    rw [hTm]
    exact cutPair_site_right h
  · intro j hj
    dsimp only
    have hw_j : w ≤ gridT w d j := by
      have h0 := gridT_mono w d (Nat.zero_le j)
      rw [gridT_zero] at h0
      exact h0
    have hj_j1 : gridT w d j ≤ gridT w d (j + 1) := gridT_mono w d (by omega)
    have hj1_wD : gridT w d (j + 1) ≤ w + Dtot :=
      le_trans (gridT_mono w d (by omega : j + 1 ≤ m)) (le_of_eq hTm)
    have hw_j1 : w ≤ gridT w d (j + 1) := le_trans hw_j hj_j1
    obtain ⟨z1, lA, eA, a1, d1, hlA, heA, hcsA, hqA⟩ := split_word hw_j1 hj1_wD h
    obtain ⟨z2, lB, eB, a2, d2, hlB, heB, hcsB, hqB⟩ := split_word hw_j hj_j1 heA
    have hlater_j := join_word hj_j1 hj1_wD hlA hlB
    have hcs_j : cs = (lA ++ lB) ++ eB := by
      simp only [hcsA, hcsB, List.append_assoc]
    have hOrd_j_z2 : sqModOrdCut n PhysicalScale.M w (w + Dtot) cs x y q
        (gridT w d j) z2 :=
      ⟨lA ++ lB, eB, _, _, hlater_j, heB, hcs_j, by omega⟩
    have hz2 : cutSite h (gridT w d j) = z2 :=
      cutPair_site_of_modOrdCut h ⟨hw_j, le_trans hj_j1 hj1_wD⟩ hOrd_j_z2
    have hz1 : cutSite h (gridT w d (j + 1)) = z1 :=
      cutPair_site_of_modOrdCut h ⟨hw_j1, hj1_wD⟩
        (⟨lA, eA, _, _, hlA, heA, hcsA, hqA⟩ :
          sqModOrdCut n PhysicalScale.M w (w + Dtot) cs x y q (gridT w d (j + 1)) z1)
    have hr_j : gridT w d j ∈ Icc w (w + Dtot) := ⟨hw_j, le_trans hj_j1 hj1_wD⟩
    have hr_j1 : gridT w d (j + 1) ∈ Icc w (w + Dtot) := ⟨hw_j1, hj1_wD⟩
    have hwL_j := (cutPair_eq_of_routes h hr_j hlater_j hcs_j).2
    have hwL_j1 := (cutPair_eq_of_routes h hr_j1 hlA hcsA).2
    have hd2_eq : d2 =
        cutLaterW h (gridT w d j) - cutLaterW h (gridT w d (j + 1)) := by
      omega
    have hhl : word n PhysicalScale.M (gridT w d j)
        (cutSite h (gridT w d (j + 1)))
        (Ioc (gridT w d j) (gridT w d (j + 1))) lB
        (cutSite h (gridT w d j))
        (cutLaterW h (gridT w d j) - cutLaterW h (gridT w d (j + 1))) := by
      rw [hz1, hz2, ← hd2_eq]
      exact hlB
    exact ⟨lB, hhl⟩
  · have hsum := sum_range_antitele
      (fun j => cutLaterW h (gridT w d j)) m
    have h0 : cutLaterW h (gridT w d 0) = q := by
      rw [gridT_zero]
      exact cutPair_laterW_left h
    have hm : cutLaterW h (gridT w d m) = 0 := by
      rw [hTm]
      exact cutPair_laterW_right h
    rw [h0, hm] at hsum
    simpa using hsum
  · rfl
  · rfl
lemma modCutPos_left_of_route {n : Counts} {s t : Time}
    {cs : List ℤ} {x y q : ℤ} (hst : s ≤ t)
    (hr : word n PhysicalScale.M s y (Ioc s t) cs x q) :
    sqModCutPos n PhysicalScale.M s t cs x y q s false x := by
  obtain ⟨p, ho⟩ := sqModOrdCut_of_route le_rfl hst hr
  have hpx : p = x := sqModOrdCut_at_left ho
  subst p
  exact ho

lemma piece_cut_modOrdCut {n : Counts} {w d Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : word n PhysicalScale.M w y (Ioc w (w + Dtot)) cs x q)
    {i : ℕ} (hw_a : w ≤ gridT w d i)
    (hab : gridT w d i ≤ gridT w d (i + 1))
    (hb_wD : gridT w d (i + 1) ≤ w + Dtot)
    (r' : Time) (hr'lo : gridT w d i ≤ r') (hr'hi : r' ≤ gridT w d (i + 1))
    {p : ℤ} (hOrd_g : sqModOrdCut n PhysicalScale.M w (w + Dtot) cs x y q r' p) :
    ∃ cs_p : List ℤ,
      word n PhysicalScale.M (gridT w d i) (cutSite h (gridT w d (i + 1)))
          (Ioc (gridT w d i) (gridT w d (i + 1))) cs_p
          (cutSite h (gridT w d i))
          (cutLaterW h (gridT w d i) - cutLaterW h (gridT w d (i + 1))) ∧
      sqModOrdCut n PhysicalScale.M (gridT w d i) (gridT w d (i + 1)) cs_p
        (cutSite h (gridT w d i)) (cutSite h (gridT w d (i + 1)))
        (cutLaterW h (gridT w d i) - cutLaterW h (gridT w d (i + 1))) r' p := by
  set a := gridT w d i
  set b := gridT w d (i + 1)
  have hw_b : w ≤ b := le_trans hw_a hab
  have hr'_wD : r' ≤ w + Dtot := le_trans hr'hi hb_wD
  have ha_Icc : a ∈ Icc w (w + Dtot) := ⟨hw_a, le_trans hab hb_wD⟩
  have hb_Icc : b ∈ Icc w (w + Dtot) := ⟨hw_b, hb_wD⟩
  obtain ⟨zC, lC, eC, aC, dC, hlC, heC, hcsC, hqC⟩ := split_word hw_b hb_wD h
  have hOrdC : sqModOrdCut n PhysicalScale.M w (w + Dtot) cs x y q b zC :=
    ⟨lC, eC, _, _, hlC, heC, hcsC, hqC⟩
  have hzC : cutSite h b = zC := cutPair_site_of_modOrdCut h hb_Icc hOrdC
  obtain ⟨zB, lB, eB, aB, dB, hlB, heB, hcsB, hqB⟩ :=
    split_word (le_trans hw_a hr'lo) hr'hi heC
  obtain ⟨zA, lA, eA, aA, dA, hlA, heA, hcsA, hqA⟩ :=
    split_word hw_a hr'lo heB
  have hlater_r' := join_word hr'hi hb_wD hlC hlB
  have hcs_r' : cs = (lC ++ lB) ++ eB := by
    simp only [hcsC, hcsB, List.append_assoc]
  have hOrd_r'_zB : sqModOrdCut n PhysicalScale.M w (w + Dtot) cs x y q r' zB :=
    ⟨lC ++ lB, eB, _, _, hlater_r', heB, hcs_r', by omega⟩
  have hzB_eq : zB = p := sqModOrdCut_unique_at hOrd_r'_zB hOrd_g
  have hlater_a := join_word hr'lo hr'_wD hlater_r' hlA
  have hcs_a : cs = (lC ++ lB ++ lA) ++ eA := by
    simp only [hcsC, hcsB, hcsA, List.append_assoc]
  have hOrd_a_zA : sqModOrdCut n PhysicalScale.M w (w + Dtot) cs x y q a zA :=
    ⟨lC ++ lB ++ lA, eA, _, _, hlater_a, heA, hcs_a, by omega⟩
  have hzA : cutSite h a = zA := cutPair_site_of_modOrdCut h ha_Icc hOrd_a_zA
  have hwL_a := (cutPair_eq_of_routes h ha_Icc hlater_a hcs_a).2
  have hwL_b := (cutPair_eq_of_routes h hb_Icc hlC hcsC).2
  have hqseg : dA + dB = cutLaterW h a - cutLaterW h b := by omega
  rw [hzB_eq, ← hzC] at hlB
  rw [hzB_eq, ← hzA] at hlA
  have hpiece : word n PhysicalScale.M a (cutSite h b) (Ioc a b) (lB ++ lA)
      (cutSite h a) (dA + dB) := join_word hr'lo hr'hi hlB hlA
  have hmp : sqModOrdCut n PhysicalScale.M a b (lB ++ lA)
      (cutSite h a) (cutSite h b) (dA + dB) r' p :=
    ⟨lB, lA, dB, dA, hlB, hlA, rfl, rfl⟩
  rw [hqseg] at hpiece hmp
  exact ⟨lB ++ lA, hpiece, hmp⟩

end Modulus

end TetrominoDeposition.Sh.PhysicalScale
