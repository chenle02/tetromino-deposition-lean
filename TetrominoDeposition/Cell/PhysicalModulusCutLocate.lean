/-
Le Chen. B09 locating a global cut inside one equal grid sub-interval and matching its
junction to an ordinary cut on that sub-interval.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusGridRoutes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

lemma exists_iv_of_mono {α : Type*} [LinearOrder α] (t : ℕ → α) (ht : Monotone t)
    {m : ℕ} {x : α} (hm : 0 < m) (h0 : t 0 ≤ x) (hm' : x ≤ t m) :
    ∃ i : ℕ, i < m ∧ t i ≤ x ∧ x ≤ t (i + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hx : x ≤ t m
      · by_cases hm0 : m = 0
        · subst m
          have heq : t 0 = x := le_antisymm h0 hx
          refine ⟨0, by omega, ?_, ?_⟩
          · exact le_of_eq heq
          · exact le_trans (le_of_eq heq.symm) (ht (by omega : (0 : ℕ) ≤ 0 + 1))
        · obtain ⟨i, hi, hlo, hhi⟩ := ih (by omega) hx
          exact ⟨i, by omega, hlo, hhi⟩
      · have htx : t m < x := lt_of_not_ge hx
        exact ⟨m, by omega, le_of_lt htx, hm'⟩

lemma modCutPos_left_of_route {n : Counts} {bm : Bits} {s t : Time}
    {cs : List ℤ} {x y q : ℤ} (hst : s ≤ t)
    (hr : Route n (marks bm) s y (Ioc s t) cs x q) :
    modCutPos n (marks bm) s t cs x y q s false x := by
  obtain ⟨p, ho⟩ := modOrdCut_of_route le_rfl hst hr
  have hpx : p = x := modOrdCut_at_left ho
  subst p
  exact ho

lemma piece_cut_modOrdCut {n : Counts} {bm : Bits} {w d Dtot : Time}
    {cs : List ℤ} {x y q : ℤ}
    (h : Route n (marks bm) w y (Ioc w (w + Dtot)) cs x q)
    {i : ℕ} (hw_a : w ≤ gridT w d i)
    (hab : gridT w d i ≤ gridT w d (i + 1))
    (hb_wD : gridT w d (i + 1) ≤ w + Dtot)
    (r' : Time) (hr'lo : gridT w d i ≤ r') (hr'hi : r' ≤ gridT w d (i + 1))
    {p : ℤ} (hOrd_g : modOrdCut n (marks bm) w (w + Dtot) cs x y q r' p) :
    ∃ cs_p : List ℤ,
      Route n (marks bm) (gridT w d i) (cutSite h (gridT w d (i + 1)))
          (Ioc (gridT w d i) (gridT w d (i + 1))) cs_p
          (cutSite h (gridT w d i))
          (cutLaterW h (gridT w d i) - cutLaterW h (gridT w d (i + 1))) ∧
      modOrdCut n (marks bm) (gridT w d i) (gridT w d (i + 1)) cs_p
        (cutSite h (gridT w d i)) (cutSite h (gridT w d (i + 1)))
        (cutLaterW h (gridT w d i) - cutLaterW h (gridT w d (i + 1))) r' p := by
  set a := gridT w d i
  set b := gridT w d (i + 1)
  have hw_b : w ≤ b := le_trans hw_a hab
  have hr'_wD : r' ≤ w + Dtot := le_trans hr'hi hb_wD
  have ha_Icc : a ∈ Icc w (w + Dtot) := ⟨hw_a, le_trans hab hb_wD⟩
  have hb_Icc : b ∈ Icc w (w + Dtot) := ⟨hw_b, hb_wD⟩
  obtain ⟨zC, lC, eC, aC, dC, hlC, heC, hcsC, hqC⟩ := cut_route hw_b hb_wD h
  have hOrdC : modOrdCut n (marks bm) w (w + Dtot) cs x y q b zC :=
    ⟨lC, eC, _, _, hlC, heC, hcsC, hqC⟩
  have hzC : cutSite h b = zC := cutPair_site_of_modOrdCut h hb_Icc hOrdC
  obtain ⟨zB, lB, eB, aB, dB, hlB, heB, hcsB, hqB⟩ :=
    cut_route (le_trans hw_a hr'lo) hr'hi heC
  obtain ⟨zA, lA, eA, aA, dA, hlA, heA, hcsA, hqA⟩ :=
    cut_route hw_a hr'lo heB
  have hlater_r' := join_route hr'hi hb_wD hlC hlB
  have hcs_r' : cs = (lC ++ lB) ++ eB := by
    simp only [hcsC, hcsB, List.append_assoc]
  have hOrd_r'_zB : modOrdCut n (marks bm) w (w + Dtot) cs x y q r' zB :=
    ⟨lC ++ lB, eB, _, _, hlater_r', heB, hcs_r', by omega⟩
  have hzB_eq : zB = p := modOrdCut_unique_at hOrd_r'_zB hOrd_g
  have hlater_a := join_route hr'lo hr'_wD hlater_r' hlA
  have hcs_a : cs = (lC ++ lB ++ lA) ++ eA := by
    simp only [hcsC, hcsB, hcsA, List.append_assoc]
  have hOrd_a_zA : modOrdCut n (marks bm) w (w + Dtot) cs x y q a zA :=
    ⟨lC ++ lB ++ lA, eA, _, _, hlater_a, heA, hcs_a, by omega⟩
  have hzA : cutSite h a = zA := cutPair_site_of_modOrdCut h ha_Icc hOrd_a_zA
  have hwL_a := (cutPair_eq_of_routes h ha_Icc hlater_a hcs_a).2
  have hwL_b := (cutPair_eq_of_routes h hb_Icc hlC hcsC).2
  have hqseg : dA + dB = cutLaterW h a - cutLaterW h b := by omega
  rw [hzB_eq, ← hzC] at hlB
  rw [hzB_eq, ← hzA] at hlA
  have hpiece : Route n (marks bm) a (cutSite h b) (Ioc a b) (lB ++ lA)
      (cutSite h a) (dA + dB) := join_route hr'lo hr'hi hlB hlA
  have hmp : modOrdCut n (marks bm) a b (lB ++ lA)
      (cutSite h a) (cutSite h b) (dA + dB) r' p :=
    ⟨lB, lA, dB, dA, hlB, hlA, rfl, rfl⟩
  rw [hqseg] at hpiece hmp
  exact ⟨lB ++ lA, hpiece, hmp⟩

end PhysicalModulus

end TetrominoDeposition.Cell
