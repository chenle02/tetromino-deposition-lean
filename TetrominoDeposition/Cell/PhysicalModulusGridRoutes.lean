/-
Le Chen. B09 equal-grid cut sites and later weights via choice from ordinary splits, and
decomposition of a physical route on (w, w+Dtot] into m equal sub-intervals with consecutive
positions and weights summing to q.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusCuts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

def gridT (w d : Time) (j : ℕ) : Time := w + (j : Time) * d

lemma gridT_zero (w d : Time) : gridT w d 0 = w := by
  simp [gridT]

lemma gridT_succ (w d : Time) (j : ℕ) : gridT w d j + d = gridT w d (j + 1) := by
  unfold gridT
  push_cast
  ring

lemma gridT_coe (w d : Time) (j : ℕ) :
    ((gridT w d j : Time) : ℝ) = (w : ℝ) + (j : ℝ) * (d : ℝ) := by
  unfold gridT
  push_cast
  ring

lemma gridT_mono (w d : Time) : Monotone (gridT w d) := by
  intro a b hab
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := NNReal.coe_nonneg d
  have hr : ((gridT w d a : Time) : ℝ) ≤ ((gridT w d b : Time) : ℝ) := by
    rw [gridT_coe, gridT_coe]
    have hmul := mul_le_mul_of_nonneg_right habR hd0
    linarith
  exact_mod_cast hr

lemma gridT_m_eq {w d Dtot : Time} {m : ℕ}
    (hDtot : (Dtot : ℝ) = (m : ℝ) * (d : ℝ)) :
    gridT w d m = w + Dtot := by
  have hr : ((gridT w d m : Time) : ℝ) = ((w + Dtot : Time) : ℝ) := by
    rw [gridT_coe]
    simp only [NNReal.coe_add]
    linarith
  exact_mod_cast hr

def cutPairPred (n : Counts) (bm : Bits) (w Dtot : Time) (cs : List ℤ)
    (x y q : ℤ) (r : Time) (pd : ℤ × ℤ) : Prop :=
  r ∈ Icc w (w + Dtot) →
  ∃ (l es : List ℤ) (dA : ℤ),
    Route n (marks bm) r y (Ioc r (w + Dtot)) l pd.1 pd.2 ∧
    Route n (marks bm) w pd.1 (Ioc w r) es x dA ∧
    cs = l ++ es ∧ q = dA + pd.2

lemma cutPairPred_exists {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q) (r : Time) :
    ∃ pd, cutPairPred n bm w Dtot cs x y q r pd := by
  by_cases hr : r ∈ Icc w (w + Dtot)
  · obtain ⟨p, ho⟩ := modOrdCut_of_route hr.1 hr.2 h
    obtain ⟨l, es, dB, dA, hl, he, hcs, hq⟩ := ho
    exact ⟨(p, dB), fun _ => ⟨l, es, dA, hl, he, hcs, hq⟩⟩
  · exact ⟨(0, 0), fun hc => (hr hc).elim⟩

noncomputable def cutPair {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q) (r : Time) : ℤ × ℤ :=
  Classical.choose (cutPairPred_exists h r)

noncomputable def cutSite {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q) (r : Time) : ℤ :=
  (cutPair h r).1

noncomputable def cutLaterW {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q) (r : Time) : ℤ :=
  (cutPair h r).2

lemma cutPair_routes {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q)
    {r : Time} (hr : r ∈ Icc w (w + Dtot)) :
    ∃ (l es : List ℤ) (dA : ℤ),
      Route n (marks bm) r y (Ioc r (w + Dtot)) l (cutSite h r) (cutLaterW h r) ∧
      Route n (marks bm) w (cutSite h r) (Ioc w r) es x dA ∧
      cs = l ++ es ∧ q = dA + cutLaterW h r := by
  have hs := Classical.choose_spec (cutPairPred_exists h r)
  exact hs hr

lemma cutPair_eq_of_routes {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q)
    {r : Time} (hr : r ∈ Icc w (w + Dtot)) {l es : List ℤ} {dB p : ℤ}
    (hl : Route n (marks bm) r y (Ioc r (w + Dtot)) l p dB)
    (hcs : cs = l ++ es) :
    cutSite h r = p ∧ cutLaterW h r = dB := by
  obtain ⟨l₀, es₀, dA₀, hl₀, _he₀, hcs₀, _hq₀⟩ := cutPair_routes h hr
  exact StripPath.agree hl₀ hl (hcs₀.symm.trans hcs)

lemma cutPair_site_of_modOrdCut {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q)
    {r : Time} (hr : r ∈ Icc w (w + Dtot)) {p : ℤ}
    (hOrd : modOrdCut n (marks bm) w (w + Dtot) cs x y q r p) :
    cutSite h r = p := by
  obtain ⟨l, es, dB, _dA, hl, _he, hcs, _hq⟩ := hOrd
  exact (cutPair_eq_of_routes h hr hl hcs).1

lemma cutPair_site_left {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q) :
    cutSite h w = x := by
  have hmem : w ∈ Icc w (w + Dtot) := ⟨le_rfl, le_add_of_nonneg_right bot_le⟩
  obtain ⟨l, es, dA, hl, he, hcs, hq⟩ := cutPair_routes h hmem
  have hOrd : modOrdCut n (marks bm) w (w + Dtot) cs x y q w (cutSite h w) :=
    ⟨l, es, _, _, hl, he, hcs, hq⟩
  exact modOrdCut_at_left hOrd

lemma cutPair_site_right {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q) :
    cutSite h (w + Dtot) = y := by
  have hmem : (w + Dtot) ∈ Icc w (w + Dtot) :=
    ⟨le_add_of_nonneg_right bot_le, le_rfl⟩
  obtain ⟨l, es, dA, hl, he, hcs, hq⟩ := cutPair_routes h hmem
  have hOrd : modOrdCut n (marks bm) w (w + Dtot) cs x y q (w + Dtot)
      (cutSite h (w + Dtot)) := ⟨l, es, _, _, hl, he, hcs, hq⟩
  exact modOrdCut_at_right hOrd

lemma cutPair_laterW_left {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q) :
    cutLaterW h w = q := by
  have hmem : w ∈ Icc w (w + Dtot) := ⟨le_rfl, le_add_of_nonneg_right bot_le⟩
  obtain ⟨l, es, dA, _hl, he, _hcs, hq⟩ := cutPair_routes h hmem
  have hne : (Ioc w w : Set Time) = ∅ := by simp
  have hw0 := (route_empty_window hne he).2.2
  omega

lemma cutPair_laterW_right {n : Counts} {bm : Bits} {w Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q) :
    cutLaterW h (w + Dtot) = 0 := by
  have hmem : (w + Dtot) ∈ Icc w (w + Dtot) :=
    ⟨le_add_of_nonneg_right bot_le, le_rfl⟩
  obtain ⟨l, es, dA, hl, _he, _hcs, _hq⟩ := cutPair_routes h hmem
  have hne : (Ioc (w + Dtot) (w + Dtot) : Set Time) = ∅ := by simp
  exact (route_empty_window hne hl).2.2

lemma sum_range_antitele (f : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (f j - f (j + 1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

lemma grid_route_decomp {n : Counts} {bm : Bits} {w d Dtot : Time} {m : ℕ}
    (hDtot : (Dtot : ℝ) = (m : ℝ) * (d : ℝ))
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q) :
    ∃ (pos qf : ℕ → ℤ),
      pos 0 = x ∧ pos m = y ∧
      (∀ j : ℕ, j < m → ∃ cs_j : List ℤ,
        Route n (marks bm) (gridT w d j) (pos (j + 1))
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
    obtain ⟨z1, lA, eA, a1, d1, hlA, heA, hcsA, hqA⟩ := cut_route hw_j1 hj1_wD h
    obtain ⟨z2, lB, eB, a2, d2, hlB, heB, hcsB, hqB⟩ := cut_route hw_j hj_j1 heA
    have hlater_j := join_route hj_j1 hj1_wD hlA hlB
    have hcs_j : cs = (lA ++ lB) ++ eB := by
      simp only [hcsA, hcsB, List.append_assoc]
    have hOrd_j_z2 : modOrdCut n (marks bm) w (w + Dtot) cs x y q
        (gridT w d j) z2 :=
      ⟨lA ++ lB, eB, _, _, hlater_j, heB, hcs_j, by omega⟩
    have hz2 : cutSite h (gridT w d j) = z2 :=
      cutPair_site_of_modOrdCut h ⟨hw_j, le_trans hj_j1 hj1_wD⟩ hOrd_j_z2
    have hz1 : cutSite h (gridT w d (j + 1)) = z1 :=
      cutPair_site_of_modOrdCut h ⟨hw_j1, hj1_wD⟩
        (⟨lA, eA, _, _, hlA, heA, hcsA, hqA⟩ :
          modOrdCut n (marks bm) w (w + Dtot) cs x y q (gridT w d (j + 1)) z1)
    have hr_j : gridT w d j ∈ Icc w (w + Dtot) := ⟨hw_j, le_trans hj_j1 hj1_wD⟩
    have hr_j1 : gridT w d (j + 1) ∈ Icc w (w + Dtot) := ⟨hw_j1, hj1_wD⟩
    have hwL_j := (cutPair_eq_of_routes h hr_j hlater_j hcs_j).2
    have hwL_j1 := (cutPair_eq_of_routes h hr_j1 hlA hcsA).2
    have hd2_eq : d2 =
        cutLaterW h (gridT w d j) - cutLaterW h (gridT w d (j + 1)) := by
      omega
    have hhl : Route n (marks bm) (gridT w d j)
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

end PhysicalModulus

end TetrominoDeposition.Cell
