/-
Le Chen. Exchange of rightmost winner positions at one cut on good clocks.
Uses L:exchange-starts (`Exchange.ExchangeStarts`, proved in `Exchange/Proof.lean`)
on the tail window `(s, hor]` and passage concatenation (`join_bound`).
-/

module
public import TetrominoDeposition.Exchange.Proof
public import TetrominoDeposition.Cell.PassageSum
public import TetrominoDeposition.Exchange.PriceIdentity.PosBasicFacts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma wbMapInt_le {a b : WithBot ℤ} (h : a ≤ b) :
    WithBot.map (fun w : ℤ => (w : ℝ)) a ≤ WithBot.map (fun w : ℤ => (w : ℝ)) b := by
  cases a with
  | bot => exact bot_le
  | coe a =>
    cases b with
    | bot => simp at h
    | coe b =>
      simp only [WithBot.map_coe]
      exact_mod_cast h

lemma pval_map_add (a b : WithBot ℤ) :
    WithBot.map (fun w : ℤ => (w : ℝ)) (a + b) =
      WithBot.map (fun w : ℤ => (w : ℝ)) a + WithBot.map (fun w : ℤ => (w : ℝ)) b := by
  cases a with
  | bot => simp
  | coe a =>
    cases b with
    | bot => simp
    | coe b =>
      rw [← WithBot.coe_add a b, WithBot.map_coe, WithBot.map_coe, WithBot.map_coe]
      push_cast
      rfl

lemma pval_sum_le {n : Graphical.Counts} {b : Bits} (hn : good n) {s r t : Time}
    (hsr : s ≤ r) (hrt : r ≤ t) (x z y : ℤ) :
    PriceSample.pval n b s r x z + PriceSample.pval n b r t z y ≤
      PriceSample.pval n b s t x y := by
  rw [WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap, ← pval_map_add]
  exact wbMapInt_le (join_bound (b := Cell.marks b) hn hsr hrt)

lemma sMax_isGreatest_of_good {n : Graphical.Counts} {b : Bits} (hn : good n)
    (t : Time) (y : ℤ) :
    IsGreatest (Set.range (fun x => PriceSample.pval n b 0 t x y))
      (PriceSample.sMax n b t y) := by
  obtain ⟨U, _hC, hU⟩ := Cell.passageComposition
  obtain ⟨-, -, -, hmax, -⟩ := (hU n hn (Cell.marks b)).2 0 t bot_le y
  have hIsG := WbMeas.ws_isGreatest (b := b) hn (bot_le : (0 : Time) ≤ t)
    (hmax (fun _ : ℤ => 0))
  have hs : PriceSample.sMax n b t y =
      (↑(U n (Cell.marks b) 0 (fun _ : ℤ => 0) t y) : WithBot ℝ) := hIsG.csSup_eq
  rw [hs]
  exact hIsG

lemma pval_le_sMax {n : Graphical.Counts} {b : Bits} (hn : good n)
    (t : Time) (x y : ℤ) :
    PriceSample.pval n b 0 t x y ≤ PriceSample.sMax n b t y :=
  (sMax_isGreatest_of_good hn t y).2 ⟨x, rfl⟩

lemma exists_pval_eq_sMax {n : Graphical.Counts} {b : Bits} (hn : good n)
    (t : Time) (y : ℤ) :
    ∃ x : ℤ, PriceSample.pval n b 0 t x y = PriceSample.sMax n b t y := by
  obtain ⟨x, hx⟩ := (sMax_isGreatest_of_good hn t y).1
  exact ⟨x, hx⟩

lemma offer_pval_le_mABot {n : Graphical.Counts} {b : Bits} (hn : good n)
    {hor : Time} (l : Ordered.Offers) (k : Fin l.size) {x y : ℤ} (hy : y = l.site k) :
    ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b 0 hor x y ≤
      PriceSample.mABot n b hor l := by
  subst hy
  unfold PriceSample.mABot
  exact le_trans (add_le_add le_rfl (pval_le_sMax hn hor x (l.site k)))
    (Finset.le_sup (f := fun k : Fin l.size => ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k)) (Finset.mem_univ k))

lemma pvalA_cand_le_mABot {n : Graphical.Counts} {b : Bits} (hn : good n)
    {hor s : Time} (hs : s ≤ hor) (l : Ordered.Offers) (k : Fin l.size) (x w : ℤ) :
    ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b 0 s x w +
        PriceSample.pval n b s hor w (l.site k) ≤
      PriceSample.mABot n b hor l := by
  have hjoin := pval_sum_le (b := b) hn (bot_le : (0 : Time) ≤ s) hs x w (l.site k)
  have htop := offer_pval_le_mABot (b := b) (hor := hor) hn l k (x := x) (y := l.site k) rfl
  rw [add_assoc]
  exact le_trans (add_le_add le_rfl hjoin) htop

lemma pvalJ_cand_le_mJBot {n : Graphical.Counts} {b : Bits} (hn : good n)
    {hor s : Time} (hs : s ≤ hor) (l : Ordered.Offers) (x w : ℤ) :
    PriceSample.pval n b 0 s x w + PriceSample.pval n b s hor w l.j ≤
      PriceSample.mJBot n b hor l := by
  have hjoin := pval_sum_le (b := b) hn (bot_le : (0 : Time) ≤ s) hs x w l.j
  have htop : PriceSample.pval n b 0 hor x l.j ≤ PriceSample.mJBot n b hor l :=
    pval_le_sMax hn hor x l.j
  exact le_trans hjoin htop

lemma passage_exchange_int {n : Graphical.Counts} {b : Bits} (hn : good n)
    {s t : Time} (hst : s ≤ t) {x y i j p q : ℤ} (hxy : x < y) (hji : j ≤ i)
    (hp : passage n (marks b) s t i x = ↑p) (hq : passage n (marks b) s t j y = ↑q) :
    ∃ k m : ℤ, passage n (marks b) s t j x = ↑k ∧ passage n (marks b) s t i y = ↑m ∧
      p + q ≤ k + m := by
  obtain ⟨cs, hcs⟩ := ((passage_coe hn hst).mp hp).1
  obtain ⟨ds, hds⟩ := ((passage_coe hn hst).mp hq).1
  obtain ⟨es, fs, a, d, he, hf, ha⟩ :=
    Exchange.exchangeStarts n (marks b) hn.1 s t hst x y hxy cs ds i j p q hcs hds hji
  have h₁ := best_weight (b := marks b) (x := j) (y := x) (q := a) hn hst ⟨es, he⟩
  have h₂ := best_weight (b := marks b) (x := i) (y := y) (q := d) hn hst ⟨fs, hf⟩
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₁))
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₂))
  rw [← hk, WithBot.coe_le_coe] at h₁
  rw [← hm, WithBot.coe_le_coe] at h₂
  exact ⟨k, m, hk.symm, hm.symm, ha.symm.le.trans (add_le_add h₁ h₂)⟩

lemma winA_winJ_swap_of_gt {n : Graphical.Counts} {b : Bits} (hn : good n)
    {hor s : Time} (hs : s ≤ hor) (l : Ordered.Offers)
    (hlj : ∀ k : Fin l.size, l.site k < l.j) {wA wJ : ℤ}
    (hwA : wA ∈ PriceSample.winSitesA n b hor l s)
    (hwJ : wJ ∈ PriceSample.winSitesJ n b hor l s) (hgt : wJ < wA) :
    wJ ∈ PriceSample.winSitesA n b hor l s ∧
      wA ∈ PriceSample.winSitesJ n b hor l s := by
  obtain ⟨k, xA, hEqA⟩ := hwA
  obtain ⟨xJ, hEqJ⟩ := hwJ
  have hMA := mABot_ne_bot_of_good (b := b) (hor := hor) hn l
  have hMJ := mJBot_ne_bot_of_good (b := b) (hor := hor) hn l
  have hneA : ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b 0 s xA wA +
      PriceSample.pval n b s hor wA (l.site k) ≠ ⊥ := by
    rw [hEqA]; exact hMA
  have hneJ : PriceSample.pval n b 0 s xJ wJ +
      PriceSample.pval n b s hor wJ l.j ≠ ⊥ := by
    rw [hEqJ]; exact hMJ
  simp only [ne_eq, WbMeas.add_bot_iff, not_or, WithBot.coe_ne_bot, false_or] at hneA hneJ
  have hp1A : passage n (marks b) 0 s xA wA ≠ ⊥ :=
    mt (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hneA.1
  have hp2A : passage n (marks b) s hor wA (l.site k) ≠ ⊥ :=
    mt (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hneA.2
  have hp1J : passage n (marks b) 0 s xJ wJ ≠ ⊥ :=
    mt (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hneJ.1
  have hp2J : passage n (marks b) s hor wJ l.j ≠ ⊥ :=
    mt (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hneJ.2
  obtain ⟨a, ha, -⟩ := optimal_weight (b := marks b) hn (bot_le : (0 : Time) ≤ s) hp1A
  obtain ⟨d, hd, -⟩ := optimal_weight (b := marks b) hn hs hp2A
  obtain ⟨bb, hb, -⟩ := optimal_weight (b := marks b) hn (bot_le : (0 : Time) ≤ s) hp1J
  obtain ⟨e, he, -⟩ := optimal_weight (b := marks b) hn hs hp2J
  have pv_a : PriceSample.pval n b 0 s xA wA = ((a : ℝ) : WithBot ℝ) :=
    WbMeas.pval_of_passage_eq ha
  have pv_d : PriceSample.pval n b s hor wA (l.site k) = ((d : ℝ) : WithBot ℝ) :=
    WbMeas.pval_of_passage_eq hd
  have pv_b : PriceSample.pval n b 0 s xJ wJ = ((bb : ℝ) : WithBot ℝ) :=
    WbMeas.pval_of_passage_eq hb
  have pv_e : PriceSample.pval n b s hor wJ l.j = ((e : ℝ) : WithBot ℝ) :=
    WbMeas.pval_of_passage_eq he
  obtain ⟨MA, hMAc⟩ := WithBot.ne_bot_iff_exists.mp hMA
  obtain ⟨MJ, hMJc⟩ := WithBot.ne_bot_iff_exists.mp hMJ
  rw [pv_a, pv_d, ← hMAc] at hEqA
  rw [pv_b, pv_e, ← hMJc] at hEqJ
  have hEqA' : l.offer k + a + d = MA := by exact_mod_cast hEqA
  have hEqJ' : bb + e = MJ := by exact_mod_cast hEqJ
  obtain ⟨k', m', hk', hm', hsum⟩ := passage_exchange_int hn hs (hlj k) hgt.le hd he
  have pv_k : PriceSample.pval n b s hor wJ (l.site k) = ((k' : ℝ) : WithBot ℝ) :=
    WbMeas.pval_of_passage_eq hk'
  have pv_m : PriceSample.pval n b s hor wA l.j = ((m' : ℝ) : WithBot ℝ) :=
    WbMeas.pval_of_passage_eq hm'
  have hc1 := pvalA_cand_le_mABot (b := b) hn hs l k xJ wJ
  rw [pv_b, pv_k, ← hMAc] at hc1
  have hr1 : l.offer k + bb + k' ≤ MA := by exact_mod_cast hc1
  have hc2 := pvalJ_cand_le_mJBot (b := b) hn hs l xA wA
  rw [pv_a, pv_m, ← hMJc] at hc2
  have hr2 : a + m' ≤ MJ := by exact_mod_cast hc2
  have hsumR : (d : ℝ) + (e : ℝ) ≤ (k' : ℝ) + (m' : ℝ) := by exact_mod_cast hsum
  have e1 : l.offer k + bb + k' = MA := by
    linarith only [hEqA', hEqJ', hsumR, hr1, hr2]
  have e2 : a + m' = MJ := by
    linarith only [hEqA', hEqJ', hsumR, hr1, hr2]
  constructor
  · refine ⟨k, xJ, ?_⟩
    rw [pv_b, pv_k, ← hMAc]
    exact_mod_cast e1
  · refine ⟨xA, ?_⟩
    rw [pv_a, pv_m, ← hMJc]
    exact_mod_cast e2

lemma posA_le_posJ {n : Graphical.Counts} {b : Bits} (hn : good n)
    {hor s : Time} (hs : s ≤ hor) (l : Ordered.Offers)
    (hlj : ∀ k : Fin l.size, l.site k < l.j) :
    PriceSample.posA n b hor l s ≤ PriceSample.posJ n b hor l s := by
  have hfinJ := winSitesJ_finite_of_good (b := b) hn hs l
  apply csSup_le (winSitesA_nonempty_of_good (b := b) hn hs l)
  intro w hw
  by_contra hgt
  have hgt' : PriceSample.posJ n b hor l s < w := lt_of_not_ge hgt
  have hwJ : w ∈ PriceSample.winSitesJ n b hor l s :=
    (winA_winJ_swap_of_gt hn hs l hlj hw (posJ_mem_winSitesJ hn hs l) hgt').2
  have hle : w ≤ PriceSample.posJ n b hor l s :=
    le_csSup hfinJ.bddAbove hwJ
  omega

end TetrominoDeposition.Exchange.PriceIdentity
