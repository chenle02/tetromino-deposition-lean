/-
Le Chen. posA as the finite maximum of the selected rightmost positions to
maximizing list endpoints over maxIdx (independent of the cut time r).
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.SelPosWSet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

/-- Indices `k` of `l` achieving the class maximum `mABot`. -/
def maxIdx (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) : Finset (Fin l.size) :=
  Finset.univ.filter (fun k =>
    ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k) =
      PriceSample.mABot n b hor l)

lemma maxIdx_mem_iff {n : Counts} {b : Bits} {hor : Time} {l : Ordered.Offers} {k : Fin l.size} :
    k ∈ maxIdx n b hor l ↔
      ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k) =
        PriceSample.mABot n b hor l := by
  simp [maxIdx]

lemma maxIdx_nonempty {n : Counts} {b : Bits} (_hn : good n) {hor : Time}
    (l : Ordered.Offers) : (maxIdx n b hor l).Nonempty := by
  have hne : (Finset.univ : Finset (Fin l.size)).Nonempty :=
    ⟨(⟨0, l.nonempty⟩ : Fin l.size), Finset.mem_univ _⟩
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun k : Fin l.size => ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k))
  refine ⟨k₀, maxIdx_mem_iff.mpr ?_⟩
  exact hk₀.symm

lemma offer_sMax_le_mABot {n : Counts} {b : Bits} {hor : Time} (l : Ordered.Offers)
    (k : Fin l.size) :
    ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k) ≤
      PriceSample.mABot n b hor l := by
  unfold PriceSample.mABot
  exact Finset.le_sup (f := fun k : Fin l.size =>
    ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k)) (Finset.mem_univ k)

lemma wbAddLeftCancel {a x y : WithBot ℝ} (ha : a ≠ ⊥) (h : a + x = a + y) : x = y :=
  WithBot.add_left_cancel ha h

lemma mem_winSitesA_iff_maxIdx {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) (w : ℤ) :
    w ∈ PriceSample.winSitesA n b hor l r ↔
      ∃ k ∈ maxIdx n b hor l, w ∈ wSet1 n b hor (l.site k) r := by
  constructor
  · intro hw
    obtain ⟨k, x, heq⟩ := hw
    have hXle : PriceSample.pval n b 0 r x w + PriceSample.pval n b r hor w (l.site k) ≤
        PriceSample.sMax n b hor (l.site k) :=
      le_trans (pval_sum_le (b := b) (s := (0 : Time)) hn (bot_le : (0 : Time) ≤ r) hrh x w (l.site k))
        (pval_le_sMax (b := b) hn hor x (l.site k))
    rw [add_assoc] at heq
    have hoff := offer_sMax_le_mABot (n := n) (b := b) (hor := hor) l k
    have hcomb : ((l.offer k : ℝ) : WithBot ℝ) +
          (PriceSample.pval n b 0 r x w + PriceSample.pval n b r hor w (l.site k)) ≤
        ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k) :=
      add_le_add le_rfl hXle
    rw [heq] at hcomb
    have heqS : ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k) =
        PriceSample.mABot n b hor l :=
      le_antisymm hoff hcomb
    refine ⟨k, maxIdx_mem_iff.mpr heqS,
      (wSet1_eq_exists (b := b) hn hrh (l.site k) w).mpr ⟨x, ?_⟩⟩
    apply wbAddLeftCancel (a := ((l.offer k : ℝ) : WithBot ℝ)) (WithBot.coe_ne_bot)
    exact heq.trans heqS.symm
  · rintro ⟨k, hk, hw⟩
    have hk' := maxIdx_mem_iff.mp hk
    obtain ⟨x, hx⟩ := (wSet1_eq_exists (b := b) hn hrh (l.site k) w).mp hw
    refine ⟨k, x, ?_⟩
    rw [add_assoc, hx, hk']


lemma selPos_site_le_posA {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) {k : Fin l.size} (hk : k ∈ maxIdx n b hor l) :
    selPos n b hor r (l.site k) ≤ PriceSample.posA n b hor l r := by
  have hmemW := (selPos_isGreatest_wSet1 (b := b) hn hrh (l.site k)).1
  have hmemA : selPos n b hor r (l.site k) ∈ PriceSample.winSitesA n b hor l r :=
    (mem_winSitesA_iff_maxIdx hn hrh l _).mpr ⟨k, hk, hmemW⟩
  have hfinA := winSitesA_finite_of_good (b := b) hn hrh l
  exact le_csSup hfinA.bddAbove hmemA

lemma exists_maxIdx_selPos_eq_posA {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) :
    ∃ k ∈ maxIdx n b hor l,
      selPos n b hor r (l.site k) = PriceSample.posA n b hor l r := by
  have hposA : PriceSample.posA n b hor l r ∈ PriceSample.winSitesA n b hor l r :=
    posA_mem_winSitesA hn hrh l
  obtain ⟨k, hk, hw⟩ := (mem_winSitesA_iff_maxIdx hn hrh l _).mp hposA
  refine ⟨k, hk, le_antisymm (selPos_site_le_posA hn hrh l hk) ?_⟩
  exact (selPos_isGreatest_wSet1 (b := b) hn hrh (l.site k)).2 hw

lemma posJ_eq_selPos_j {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) :
    PriceSample.posJ n b hor l r = selPos n b hor r l.j :=
  (selPos_eq_posJ hn hrh l).symm

end TetrominoDeposition.Exchange.PriceIdentity
