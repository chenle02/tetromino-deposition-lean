/-
Le Chen. Pointwise bounds on unbotD values of passages, dA, dJ and hMax on good
clocks with exactDepth, uniform over subwindow cuts r <= hor.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.ScoreBridge
public import TetrominoDeposition.Exchange.PriceIdentity.WinExchange
public import TetrominoDeposition.Exchange.PriceIdentity.GBase
public import TetrominoDeposition.Exchange.PriceIdentity.KBot
public import TetrominoDeposition.Exchange.PriceIdentity.BridgeMeas
public import TetrominoDeposition.Exchange.PriceIdentity.BelowStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma wb_le_of_add_le_of_nonneg {a b c : WithBot ℝ} (hc : (0 : WithBot ℝ) ≤ c)
    (h : a + c ≤ b) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | coe x =>
    cases c with
    | bot => simp at hc
    | coe z =>
      have hz : (0 : ℝ) ≤ z := by exact_mod_cast hc
      cases b with
      | bot =>
        rw [← WithBot.coe_add] at h
        have hbot : ((x + z : ℝ) : WithBot ℝ) = ⊥ := le_antisymm h bot_le
        simp at hbot
      | coe y =>
        rw [← WithBot.coe_add] at h
        have hxy : x + z ≤ y := WithBot.coe_le_coe.mp h
        exact WithBot.coe_le_coe.mpr (by linarith)

lemma abs_unbotD_add_le (a b : WithBot ℝ) :
    |WithBot.unbotD 0 (a + b)| ≤ |WithBot.unbotD 0 a| + |WithBot.unbotD 0 b| := by
  cases a with
  | bot =>
    cases b with
    | bot => simp
    | coe y => simp
  | coe x =>
    cases b with
    | bot => simp
    | coe y =>
      rw [← WithBot.coe_add]
      simp only [WithBot.unbotD_coe]
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self x, le_abs_self y, neg_abs_le x, neg_abs_le y]

lemma abs_unbotD_max_le (a b : WithBot ℝ) :
    |WithBot.unbotD 0 (max a b)| ≤ |WithBot.unbotD 0 a| + |WithBot.unbotD 0 b| := by
  cases a with
  | bot =>
    cases b with
    | bot => simp
    | coe y => simp
  | coe x =>
    cases b with
    | bot => simp
    | coe y =>
      rw [← WithBot.coe_max]
      simp only [WithBot.unbotD_coe]
      rcases le_total x y with h | h
      · rw [max_eq_right h]; linarith [abs_nonneg x, abs_nonneg y]
      · rw [max_eq_left h]; linarith [abs_nonneg x, abs_nonneg y]

lemma pval_coe_of_passage_coe {n : Counts} {b : Bits} {s t : Time} {x y : ℤ} {q : ℤ}
    (h : passage n (marks b) s t x y = (q : WithBot ℤ)) :
    PriceSample.pval n b s t x y = (((q : ℝ)) : WithBot ℝ) := by
  rw [WbMeas.pval_eq_wbmap, h]
  simp

lemma pval_diag_info {n : Counts} {b : Bits} (hn : good n) {s t : Time} (hst : s ≤ t) (y : ℤ) :
    (0 : WithBot ℝ) ≤ PriceSample.pval n b s t y y ∧
      PriceSample.pval n b s t y y ≠ ⊥ := by
  have hstay := passage_stay (b := marks b) (y := y) hn hst
  have hnb : passage n (marks b) s t y y ≠ ⊥ := by
    intro hb
    rw [hb] at hstay
    simp at hstay
  cases hp : passage n (marks b) s t y y with
  | bot => exact absurd hp hnb
  | coe q =>
    have hq : (0 : ℤ) ≤ q := by
      rw [hp] at hstay
      have h2 : ((0 : ℤ) : WithBot ℤ) ≤ ((q : ℤ) : WithBot ℤ) := hstay
      exact WithBot.coe_le_coe.mp h2
    have hqe : PriceSample.pval n b s t y y = (((q : ℝ)) : WithBot ℝ) :=
      pval_coe_of_passage_coe hp
    rw [hqe]
    constructor
    · exact_mod_cast hq
    · exact WithBot.coe_ne_bot

lemma pval_sub_le_sMax {n : Counts} {b : Bits} (hn : good n) {s t hor : Time}
    (hs : 0 ≤ s) (hst : s ≤ t) (hth : t ≤ hor) (x y : ℤ) :
    PriceSample.pval n b s t x y ≤ PriceSample.sMax n b hor y := by
  have hsh : s ≤ hor := le_trans hst hth
  have hj1 := pval_sum_le (b := b) hn hst hth x y y
  have hle1 : PriceSample.pval n b s t x y ≤ PriceSample.pval n b s hor x y :=
    wb_le_of_add_le_of_nonneg (pval_diag_info hn hth y).1 hj1
  have hj2 := pval_sum_le (b := b) hn hs hsh x x y
  rw [add_comm] at hj2
  have hle2 : PriceSample.pval n b s hor x y ≤ PriceSample.pval n b 0 hor x y :=
    wb_le_of_add_le_of_nonneg (pval_diag_info hn hs x).1 hj2
  exact le_trans (le_trans hle1 hle2) (pval_le_sMax hn hor x y)

lemma pval_unbot_nonneg {n : Counts} {b : Bits} (hn : good n) {s t : Time} (hst : s ≤ t)
    (x y : ℤ) : 0 ≤ WithBot.unbotD 0 (PriceSample.pval n b s t x y) := by
  cases hp : passage n (marks b) s t x y with
  | bot =>
    have : PriceSample.pval n b s t x y = ⊥ := by
      rw [WbMeas.pval_eq_wbmap, hp]; simp
    rw [this]; simp
  | coe q =>
    have hge : IsGreatest (weightsAt n (marks b) s t x y) q := (passage_coe hn hst).mp hp
    obtain ⟨cs, hcs⟩ := hge.1
    have hq : (0 : ℤ) ≤ q := (cell_size hcs).2.1
    have hqe := pval_coe_of_passage_coe hp
    rw [hqe]
    simp only [WithBot.unbotD_coe]
    exact_mod_cast hq

lemma hMax_unbot_bounds {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {r hor : Time} (hr : r ≤ hor) (y : ℤ) :
    0 ≤ WithBot.unbotD 0 (PriceSample.hMax n b r y) ∧
      WithBot.unbotD 0 (PriceSample.hMax n b r y) ≤
        lineScore n (marks b) y (initialWindow hor) .output 0 := by
  have hle : PriceSample.hMax n b r y ≤ PriceSample.sMax n b hor y := by
    unfold PriceSample.hMax
    apply csSup_le (Set.range_nonempty _)
    rintro z ⟨x, rfl⟩
    exact pval_sub_le_sMax hn bot_le (bot_le : (0 : Time) ≤ r) hr x y
  rw [sMax_eq_lineScore_coe hn y] at hle
  have hge := sMax_isGreatest_of_good (b := b) hn r y
  have hmem : PriceSample.hMax n b r y ∈
      Set.range (fun x => PriceSample.pval n b 0 r x y) := hge.1
  obtain ⟨x, hx⟩ := hmem
  cases hm : PriceSample.hMax n b r y with
  | bot =>
    constructor
    · simp
    · exact lineScore_nonneg (b := marks b) (z := y) (w := initialWindow hor) (side := .output) (u := 0) hn he
  | coe v =>
    change PriceSample.pval n b 0 r x y = PriceSample.hMax n b r y at hx
    have hpx : PriceSample.pval n b 0 r x y = ((v : ℝ) : WithBot ℝ) := hx.trans hm
    have h1 : (0 : ℝ) ≤ WithBot.unbotD 0 (PriceSample.pval n b 0 r x y) :=
      pval_unbot_nonneg (b := b) hn (bot_le : (0 : Time) ≤ r) x y
    have hv0 : 0 ≤ v := by
      rw [hpx] at h1
      simpa using h1
    have hvl : v ≤ lineScore n (marks b) y (initialWindow hor) .output 0 := by
      rw [hm] at hle
      exact WithBot.coe_le_coe.mp hle
    simp only [WithBot.unbotD_coe]
    exact ⟨hv0, hvl⟩

lemma pval_sub_unbot_bounds {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {r hor : Time} (hr : r ≤ hor) (x w : ℤ) :
    0 ≤ WithBot.unbotD 0 (PriceSample.pval n b r hor x w) ∧
      WithBot.unbotD 0 (PriceSample.pval n b r hor x w) ≤
        lineScore n (marks b) w (initialWindow hor) .output 0 := by
  have hle : PriceSample.pval n b r hor x w ≤ PriceSample.sMax n b hor w :=
    pval_sub_le_sMax hn bot_le hr (le_refl hor) x w
  rw [sMax_eq_lineScore_coe hn w] at hle
  have hn0 := pval_unbot_nonneg (b := b) hn hr x w
  constructor
  · exact hn0
  · cases hp : PriceSample.pval n b r hor x w with
    | bot => simpa using lineScore_nonneg (b := marks b) (z := w) (w := initialWindow hor) (side := .output) (u := 0) hn he
    | coe v =>
      simp only [hp, WithBot.unbotD_coe] at hn0 hle ⊢
      exact WithBot.coe_le_coe.mp hle

lemma dJ_unbot_bounds {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {r hor : Time} (hr : r ≤ hor) (l : Ordered.Offers) (y : ℤ) :
    0 ≤ WithBot.unbotD 0 (PriceSample.dJ n b r hor l y) ∧
      WithBot.unbotD 0 (PriceSample.dJ n b r hor l y) ≤
        lineScore n (marks b) l.j (initialWindow hor) .output 0 :=
  pval_sub_unbot_bounds (b := b) hn he hr y l.j

def uAbound (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) : ℝ :=
  ∑ k : Fin l.size, (|l.offer k| + lineScore n (marks b) (l.site k) (initialWindow hor) .output 0)

lemma uAbound_nonneg {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    (hor : Time) (l : Ordered.Offers) : 0 ≤ uAbound n b hor l := by
  apply Finset.sum_nonneg
  intro k _
  have hl := lineScore_nonneg (b := marks b) (z := l.site k) (w := initialWindow hor) (side := .output) (u := 0) hn he
  positivity

lemma dA_unbot_abs_le {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {r hor : Time} (hr : r ≤ hor) (l : Ordered.Offers) (y : ℤ) :
    |WithBot.unbotD 0 (PriceSample.dA n b r hor l y)| ≤ uAbound n b hor l := by
  classical
  have hUniv : (Finset.univ : Finset (Fin l.size)).Nonempty :=
    ⟨⟨0, l.nonempty⟩, Finset.mem_univ _⟩
  obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin l.size)) hUniv
    (fun k : Fin l.size => ((l.offer k : ℝ) : WithBot ℝ) +
      PriceSample.pval n b r hor y (l.site k))
  have hdAeq : PriceSample.dA n b r hor l y =
      ((l.offer k0 : ℝ) : WithBot ℝ) + PriceSample.pval n b r hor y (l.site k0) := hk0
  have hpv := pval_sub_unbot_bounds (b := b) hn he hr y (l.site k0)
  have hkterm : |l.offer k0| + lineScore n (marks b) (l.site k0) (initialWindow hor) .output 0 ≤
      uAbound n b hor l := by
    unfold uAbound
    apply Finset.single_le_sum (s := Finset.univ) (f := fun k : Fin l.size => (|l.offer k| + lineScore n (marks b) (l.site k) (initialWindow hor) .output 0))
    · intro k _
      have hl := lineScore_nonneg (b := marks b) (z := l.site k) (w := initialWindow hor) (side := .output) (u := 0) hn he
      positivity
    · exact Finset.mem_univ k0
  rw [hdAeq]
  have h1 := abs_unbotD_add_le (((l.offer k0 : ℝ)) : WithBot ℝ)
    (PriceSample.pval n b r hor y (l.site k0))
  have hoff : |WithBot.unbotD 0 (((l.offer k0 : ℝ)) : WithBot ℝ)| = |l.offer k0| := by simp
  rw [hoff] at h1
  have habs : |WithBot.unbotD 0 (PriceSample.pval n b r hor y (l.site k0))| =
      WithBot.unbotD 0 (PriceSample.pval n b r hor y (l.site k0)) :=
    abs_of_nonneg hpv.1
  rw [habs] at h1
  linarith

def l0Val (n : Counts) (b : Bits) (hor : Time) (i : ℤ) : ℝ :=
  lineScore n (marks b) i (initialWindow hor) .output 0

lemma l0Val_nonneg {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    (hor : Time) (i : ℤ) : 0 ≤ l0Val n b hor i :=
  lineScore_nonneg (b := marks b) (z := i) (w := initialWindow hor) (side := .output) (u := 0) hn he

lemma fArr_unbot_abs_le {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {r hor : Time} (hr : r ≤ hor) (l : Ordered.Offers) (bp : ℝ) (y : ℤ) :
    |WithBot.unbotD 0 (PriceSample.fArr n b r hor l bp y)| ≤
      uAbound n b hor l + l0Val n b hor l.j + |bp| := by
  have h1 := abs_unbotD_max_le (PriceSample.dA n b r hor l y)
    (PriceSample.dJ n b r hor l y + (bp : WithBot ℝ))
  have h2 := abs_unbotD_add_le (PriceSample.dJ n b r hor l y) ((bp : WithBot ℝ))
  rw [show WithBot.unbotD 0 ((bp : WithBot ℝ)) = bp by simp] at h2
  have hdA := dA_unbot_abs_le (b := b) hn he hr l y
  have hdJ := dJ_unbot_bounds (b := b) hn he hr l y
  have hdJabs : |WithBot.unbotD 0 (PriceSample.dJ n b r hor l y)| ≤ l0Val n b hor l.j := by
    rw [abs_of_nonneg hdJ.1]
    exact hdJ.2
  change |WithBot.unbotD 0 (max (PriceSample.dA n b r hor l y)
    (PriceSample.dJ n b r hor l y + (bp : WithBot ℝ)))| ≤ _
  dsimp only [l0Val] at *
  linarith

def uFBound (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) (bp : ℝ) : ℝ :=
  uAbound n b hor l + l0Val n b hor l.j + |bp|

lemma uFBound_nonneg {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    (hor : Time) (l : Ordered.Offers) (bp : ℝ) : 0 ≤ uFBound n b hor l bp := by
  have h1 := uAbound_nonneg (b := b) hn he hor l
  have h2 := l0Val_nonneg (b := b) hn he hor l.j
  unfold uFBound
  positivity

def cAbBound (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) (_a : ℤ) (bp : ℝ) : ℝ :=
  (uAbound n b hor l + (1 + uAbound n b hor l)) +
    (l0Val n b hor l.j + (1 + l0Val n b hor l.j) + |bp|)

lemma cAbBound_nonneg {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    (hor : Time) (l : Ordered.Offers) (a : ℤ) (bp : ℝ) : 0 ≤ cAbBound n b hor l a bp := by
  have h1 := uAbound_nonneg (b := b) hn he hor l
  have h2 := l0Val_nonneg (b := b) hn he hor l.j
  unfold cAbBound
  positivity

lemma dAb_unbot_abs_le {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {u hor : Time} (hu : u ≤ hor) (l : Ordered.Offers) (a y : ℤ) :
    |WithBot.unbotD 0 (dAb n b u a hor l y)| ≤ uAbound n b hor l + (1 + uAbound n b hor l) := by
  have hbr : |WithBot.unbotD 0 (bridgeAt n b u a y)| ≤ 1 := by
    rw [BelowMeas.bridgeAt_by_bit]
    split_ifs <;> simp
  have hmax := abs_unbotD_max_le (PriceSample.dA n b u hor l y)
    (bridgeAt n b u a y + PriceSample.dA n b u hor l a)
  have hadd := abs_unbotD_add_le (bridgeAt n b u a y) (PriceSample.dA n b u hor l a)
  have hdAy := dA_unbot_abs_le (b := b) hn he hu l y
  have hdAa := dA_unbot_abs_le (b := b) hn he hu l a
  change |WithBot.unbotD 0 (max (PriceSample.dA n b u hor l y)
    (bridgeAt n b u a y + PriceSample.dA n b u hor l a))| ≤ _
  linarith

lemma dJb_unbot_abs_le {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {u hor : Time} (hu : u ≤ hor) (l : Ordered.Offers) (a y : ℤ) :
    |WithBot.unbotD 0 (dJb n b u a hor l y)| ≤ l0Val n b hor l.j + (1 + l0Val n b hor l.j) := by
  have hbr : |WithBot.unbotD 0 (bridgeAt n b u a y)| ≤ 1 := by
    rw [BelowMeas.bridgeAt_by_bit]
    split_ifs <;> simp
  have hmax := abs_unbotD_max_le (PriceSample.dJ n b u hor l y)
    (bridgeAt n b u a y + PriceSample.dJ n b u hor l a)
  have hadd := abs_unbotD_add_le (bridgeAt n b u a y) (PriceSample.dJ n b u hor l a)
  have hdJy := dJ_unbot_bounds (b := b) hn he hu l y
  have hdJa := dJ_unbot_bounds (b := b) hn he hu l a
  have hJy : |WithBot.unbotD 0 (PriceSample.dJ n b u hor l y)| ≤ l0Val n b hor l.j := by
    rw [abs_of_nonneg hdJy.1]; exact hdJy.2
  have hJa : |WithBot.unbotD 0 (PriceSample.dJ n b u hor l a)| ≤ l0Val n b hor l.j := by
    rw [abs_of_nonneg hdJa.1]; exact hdJa.2
  change |WithBot.unbotD 0 (max (PriceSample.dJ n b u hor l y)
    (bridgeAt n b u a y + PriceSample.dJ n b u hor l a))| ≤ _
  linarith

lemma fAb_unbot_abs_le {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {u hor : Time} (hu : u ≤ hor) (l : Ordered.Offers) (a : ℤ) (bp : ℝ) (y : ℤ) :
    |WithBot.unbotD 0 (fAb n b u a hor l bp y)| ≤ cAbBound n b hor l a bp := by
  have hmax := abs_unbotD_max_le (dAb n b u a hor l y)
    (dJb n b u a hor l y + (bp : WithBot ℝ))
  have hadd := abs_unbotD_add_le (dJb n b u a hor l y) ((bp : WithBot ℝ))
  rw [show WithBot.unbotD 0 ((bp : WithBot ℝ)) = bp by simp] at hadd
  have hdA := dAb_unbot_abs_le (b := b) hn he hu l a y
  have hdJ := dJb_unbot_abs_le (b := b) hn he hu l a y
  change |WithBot.unbotD 0 (max (dAb n b u a hor l y)
    (dJb n b u a hor l y + (bp : WithBot ℝ)))| ≤ cAbBound n b hor l a bp
  unfold cAbBound
  linarith

lemma fAb_sup_fin {n : Counts} {b : Bits} (hn : good n)
    {u hor : Time} (hu : u ≤ hor) (l : Ordered.Offers) (a : ℤ) (bp : ℝ) {y : ℤ}
    (hy : fAb n b u a hor l bp y ≠ ⊥) :
    y ∈ gConeBox n hor l ∪ ({a - 1, a, a + 1} : Finset ℤ) := by
  classical
  by_contra hyB
  have hyG : y ∉ gConeBox n hor l := by
    intro h
    apply hyB
    exact Finset.mem_union_left _ h
  have hyt : y ∉ ({a - 1, a, a + 1} : Finset ℤ) := by
    intro h
    apply hyB
    exact Finset.mem_union_right _ h
  have hna : y ≠ a := by intro h; apply hyt; simp [h]
  have hnm1 : y ≠ a - 1 := by intro h; apply hyt; simp [h]
  have hnp1 : y ≠ a + 1 := by intro h; apply hyt; simp [h]
  have hbr : bridgeAt n b u a y = ⊥ :=
    BelowMeas.bridgeAt_eq_bot_of_far _ _ _ hna hnm1 hnp1
  have hzFb : PriceSample.fArr n b u hor l bp y = ⊥ :=
    fArr_eq_bot_of_not_mem_gConeBox' hn hu l bp hyG
  have hdA : PriceSample.dA n b u hor l y = ⊥ :=
    (WbMeas.max_bot_iff _ _).mp hzFb |>.1
  have hdJb2 : PriceSample.dJ n b u hor l y + (bp : WithBot ℝ) = ⊥ :=
    (WbMeas.max_bot_iff _ _).mp hzFb |>.2
  have hdJ : PriceSample.dJ n b u hor l y = ⊥ := (wb_add_bot_iff _ _).mp hdJb2
  apply hy
  simp [fAb, dAb, dJb, hdA, hdJ, hbr]

lemma pO_real_unbot_bounds {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {u hor : Time} (hu0 : 0 < u) (hu : u ≤ hor) (x y : ℤ) :
    0 ≤ WithBot.unbotD 0 (DoubleRing.real (PassBefore.pO n b 0 u x y)) ∧
      WithBot.unbotD 0 (DoubleRing.real (PassBefore.pO n b 0 u x y)) ≤ l0Val n b hor y := by
  have hZ (v : ℤ) (hv : DoubleRing.Before n b 0 u y x v) :
      0 ≤ v ∧ ((v : ℝ)) ≤ l0Val n b hor y := by
    obtain ⟨p, hsp, hpu, -, hpass⟩ := hv
    have hph : Real.toNNReal ((p : ℝ)) ≤ hor := le_trans (le_of_lt hpu) hu
    have hle := pval_sub_le_sMax (b := b) (n := n) hn (s := (0 : Time))
      (t := Real.toNNReal ((p : ℝ))) le_rfl (bot_le : (0 : Time) ≤ _) hph x y
    rw [sMax_eq_lineScore_coe hn y] at hle
    have hnn : (0 : ℝ) ≤ WithBot.unbotD 0
        (PriceSample.pval n b (0 : Time) (Real.toNNReal ((p : ℝ))) x y) :=
      pval_unbot_nonneg (b := b) hn (bot_le : (0 : Time) ≤ _) x y
    have hpv_eq : PriceSample.pval n b (0 : Time) (Real.toNNReal ((p : ℝ))) x y =
        (((v : ℝ)) : WithBot ℝ) := WbMeas.pval_of_passage_eq hpass
    rw [hpv_eq] at hle hnn
    simp only [WithBot.unbotD_coe] at hnn ⊢
    constructor
    · exact_mod_cast hnn
    · exact WithBot.coe_le_coe.mp hle
  have hpo : PassBefore.pO n b 0 u x y =
      DoubleRing.top {v : ℤ | DoubleRing.Before n b 0 u y x v} :=
    PassBefore.pO_eq_top_before hn hu0 x y
  rw [hpo]
  by_cases hne : ({v : ℤ | DoubleRing.Before n b 0 u y x v}).Nonempty
  · have hbdd : BddAbove {v : ℤ | DoubleRing.Before n b 0 u y x v} := by
      refine ⟨⌈l0Val n b hor y⌉, ?_⟩
      intro v hv
      have h1 := (hZ v hv).2
      have h2 : ((v : ℝ)) ≤ ((⌈l0Val n b hor y⌉ : ℤ) : ℝ) := by
        have hc := Int.le_ceil (l0Val n b hor y)
        linarith
      exact_mod_cast h2
    have hmem : sSup {v : ℤ | DoubleRing.Before n b 0 u y x v} ∈
        {v : ℤ | DoubleRing.Before n b 0 u y x v} := Int.csSup_mem hne hbdd
    have hq := hZ _ hmem
    unfold DoubleRing.top
    rw [ite_eq_left hne]
    have hre : DoubleRing.real (((sSup {v : ℤ | DoubleRing.Before n b 0 u y x v} : ℤ)) : WithBot ℤ) =
        (((sSup {v : ℤ | DoubleRing.Before n b 0 u y x v} : ℤ) : ℝ) : WithBot ℝ) := by
      unfold DoubleRing.real
      simp
    rw [hre]
    simp only [WithBot.unbotD_coe]
    exact ⟨by exact_mod_cast hq.1, hq.2⟩
  · unfold DoubleRing.top
    rw [ite_eq_right hne]
    simp [DoubleRing.real, l0Val_nonneg (b := b) hn he hor y]

lemma hMaxB_unbot_bounds {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {u hor : Time} (hu0 : 0 < u) (hu : u ≤ hor) (y : ℤ) :
    0 ≤ WithBot.unbotD 0 (PassBefore.hMaxB n b u y) ∧
      WithBot.unbotD 0 (PassBefore.hMaxB n b u y) ≤ l0Val n b hor y := by
  have hrange_le (z : WithBot ℝ)
      (hz : z ∈ Set.range (fun x => DoubleRing.real (PassBefore.pO n b 0 u x y))) :
      z ≤ ((l0Val n b hor y : ℝ) : WithBot ℝ) := by
    obtain ⟨x, rfl⟩ := hz
    change DoubleRing.real (PassBefore.pO n b 0 u x y) ≤ ((l0Val n b hor y : ℝ) : WithBot ℝ)
    have h := (pO_real_unbot_bounds (b := b) hn he hu0 hu x y).2
    cases hp : DoubleRing.real (PassBefore.pO n b 0 u x y) with
    | bot => exact bot_le
    | coe v =>
      simp only [hp, WithBot.unbotD_coe] at h ⊢
      exact WithBot.coe_le_coe.mpr h
  have hbdd : BddAbove (Set.range (fun x => DoubleRing.real (PassBefore.pO n b 0 u x y))) :=
    ⟨_, by rintro z hz; exact hrange_le z hz⟩
  have hle : PassBefore.hMaxB n b u y ≤ ((l0Val n b hor y : ℝ) : WithBot ℝ) := by
    unfold PassBefore.hMaxB
    apply csSup_le (Set.range_nonempty _)
    exact hrange_le
  have h0le (x : ℤ) : (0 : WithBot ℝ) ≤ DoubleRing.real (PassBefore.pO n b 0 u x y) ∨
      DoubleRing.real (PassBefore.pO n b 0 u x y) = ⊥ := by
    have h := (pO_real_unbot_bounds (b := b) hn he hu0 hu x y).1
    cases hp : DoubleRing.real (PassBefore.pO n b 0 u x y) with
    | bot => exact Or.inr rfl
    | coe v =>
      simp only [hp, WithBot.unbotD_coe] at h
      left
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h)
  cases hm : PassBefore.hMaxB n b u y with
  | bot =>
    constructor
    · simp
    · exact l0Val_nonneg (b := b) hn he hor y
  | coe v =>
    have hvle : v ≤ l0Val n b hor y := by
      rw [hm] at hle
      exact WithBot.coe_le_coe.mp hle
    have hne0 : ∃ x, DoubleRing.real (PassBefore.pO n b 0 u x y) ≠ ⊥ := by
      by_contra hall
      push Not at hall
      have hle_bot : PassBefore.hMaxB n b u y ≤ (⊥ : WithBot ℝ) := by
        unfold PassBefore.hMaxB
        apply csSup_le (Set.range_nonempty _)
        rintro z ⟨x, rfl⟩
        show DoubleRing.real (PassBefore.pO n b 0 u x y) ≤ (⊥ : WithBot ℝ)
        rw [hall x]
      have heq : PassBefore.hMaxB n b u y = (⊥ : WithBot ℝ) := le_antisymm hle_bot bot_le
      rw [hm] at heq
      exact WithBot.coe_ne_bot heq
    obtain ⟨x0, hx0⟩ := hne0
    have hx0le := le_csSup hbdd (Set.mem_range_self x0)
    have h0x0 : (0 : WithBot ℝ) ≤ DoubleRing.real (PassBefore.pO n b 0 u x0 y) := by
      rcases h0le x0 with h | h
      · exact h
      · exact absurd h hx0
    have hv0wb : (0 : WithBot ℝ) ≤ ((v : ℝ) : WithBot ℝ) := by
      rw [← hm]
      exact le_trans h0x0 hx0le
    have hv0 : (0 : ℝ) ≤ v := WithBot.coe_le_coe.mp hv0wb
    simp only [WithBot.unbotD_coe]
    exact ⟨hv0, hvle⟩

lemma shiftArr_eq_opts {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} (y : ℤ) :
    PriceSample.shiftArr F lab y = ⊥ ∨ PriceSample.shiftArr F lab y = F y ∨
      PriceSample.shiftArr F lab y = F (y + 1) := by
  unfold PriceSample.shiftArr
  by_cases h1 : lab y = some true
  · by_cases h2 : lab (y + 1) = some true
    · refine Or.inr (Or.inr ?_)
      rw [ite_eq_left h1, ite_eq_left h2]
      exact max_eq_right (bot_le : (⊥ : WithBot ℝ) ≤ F (y + 1))
    · refine Or.inl ?_
      rw [ite_eq_left h1, ite_eq_right h2]
      exact max_eq_right (le_refl _)
  · by_cases h2 : lab (y + 1) = some true
    · rcases le_total (F y) (F (y + 1)) with hle | hle
      · refine Or.inr (Or.inr ?_)
        rw [ite_eq_right h1, ite_eq_left h2, max_eq_right hle]
      · refine Or.inr (Or.inl ?_)
        rw [ite_eq_right h1, ite_eq_left h2, max_eq_left hle]
    · refine Or.inr (Or.inl ?_)
      rw [ite_eq_right h1, ite_eq_right h2]
      exact max_eq_left (bot_le : (⊥ : WithBot ℝ) ≤ F y)

lemma abs_unbotD_shiftArr_le {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} (y : ℤ) :
    |WithBot.unbotD 0 (PriceSample.shiftArr F lab y)| ≤
      |WithBot.unbotD 0 (F y)| + |WithBot.unbotD 0 (F (y + 1))| := by
  rcases shiftArr_eq_opts (F := F) (lab := lab) y with h | h | h <;> rw [h]
  · have h0 : WithBot.unbotD 0 (⊥ : WithBot ℝ) = 0 := rfl
    rw [h0, abs_zero]
    linarith [abs_nonneg (WithBot.unbotD 0 (F y)), abs_nonneg (WithBot.unbotD 0 (F (y + 1)))]
  · linarith [abs_nonneg (WithBot.unbotD 0 (F (y + 1)))]
  · linarith [abs_nonneg (WithBot.unbotD 0 (F y))]

lemma shiftArr_mem_box_fin {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} {S_fin : Finset ℤ}
    (hsub : ∀ z, F z ≠ ⊥ → z ∈ S_fin) {y : ℤ}
    (hy : PriceSample.shiftArr F lab y ≠ ⊥) :
    y ∈ S_fin ∪ S_fin.image (fun z => z - 1) := by
  classical
  rcases shiftArr_eq_opts (F := F) (lab := lab) y with h | h | h
  · exact absurd h hy
  · rw [h] at hy
    exact Finset.mem_union_left _ (hsub y hy)
  · rw [h] at hy
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨y + 1, hsub (y + 1) hy, by ring⟩

def bxG (n : Counts) (hor : Time) (l : Ordered.Offers) : Finset ℤ :=
  gConeBox n hor l ∪ (gConeBox n hor l).image (fun z => z - 1)

def bxGL (n : Counts) (hor : Time) (l : Ordered.Offers) (a : ℤ) : Finset ℤ :=
  (gConeBox n hor l ∪ ({a - 1, a, a + 1} : Finset ℤ)) ∪
    (gConeBox n hor l ∪ ({a - 1, a, a + 1} : Finset ℤ)).image (fun z => z - 1)

lemma l0Sum_nonneg {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    (hor : Time) (S : Finset ℤ) : 0 ≤ ∑ y ∈ S, l0Val n b hor y :=
  Finset.sum_nonneg (fun y _ => l0Val_nonneg (b := b) hn he hor y)

lemma l0_le_sum {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    (hor : Time) (S : Finset ℤ) {y : ℤ} (hy : y ∈ S) :
    l0Val n b hor y ≤ ∑ z ∈ S, l0Val n b hor z :=
  Finset.single_le_sum (f := fun z : ℤ => l0Val n b hor z) (s := S)
    (fun z _ => l0Val_nonneg (b := b) hn he hor z) hy

lemma gBot_unbot_abs_le {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {r hor : Time} (hr : r ≤ hor) (l : Ordered.Offers) (bp : ℝ) :
    |WithBot.unbotD 0 (gBot n b r hor l bp)| ≤
      3 * uFBound n b hor l bp + ∑ y ∈ bxG n hor l, l0Val n b hor y := by
  classical
  have hgis := gBot_isGreatest_of_good (b := b) (r := r) (hor := hor) hn l bp
  obtain ⟨y0, hy0⟩ := hgis.1
  change PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y0 + PriceSample.hMax n b r y0 =
      gBot n b r hor l bp at hy0
  by_cases hP : PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y0 = ⊥
  · have hgb : gBot n b r hor l bp = ⊥ := by
      rw [← hy0, hP, WithBot.bot_add]
    have hu0 : WithBot.unbotD 0 (gBot n b r hor l bp) = 0 := by rw [hgb]; rfl
    have hCf := uFBound_nonneg (b := b) hn he hor l bp
    have hS := l0Sum_nonneg (b := b) hn he hor (bxG n hor l)
    rw [hu0, abs_zero]
    linarith
  · have hy0Bx : y0 ∈ bxG n hor l := by
      unfold bxG
      exact shiftArr_mem_box_fin (S_fin := gConeBox n hor l)
        (fun z hz => by
          by_contra hzG
          exact hz (fArr_eq_bot_of_not_mem_gConeBox' hn hr l bp hzG)) hP
    have hsh := abs_unbotD_shiftArr_le (F := PriceSample.fArr n b r hor l bp)
      (lab := PriceSample.labAt n b r hor l bp) y0
    have hf1 := fArr_unbot_abs_le (b := b) hn he hr l bp y0
    have hf2 := fArr_unbot_abs_le (b := b) hn he hr l bp (y0 + 1)
    have hCf := uFBound_nonneg (b := b) hn he hor l bp
    unfold uFBound at hf1 hf2 hCf
    have hh := hMax_unbot_bounds (b := b) hn he hr y0
    have hS := l0_le_sum (b := b) hn he hor (bxG n hor l) hy0Bx
    rw [← hy0]
    have hA := abs_unbotD_add_le (PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y0) (PriceSample.hMax n b r y0)
    have hHabs : |WithBot.unbotD 0 (PriceSample.hMax n b r y0)| ≤ l0Val n b hor y0 := by
      rw [abs_of_nonneg hh.1]; exact hh.2
    unfold uFBound
    linarith

lemma gLeftBot_unbot_abs_le {n : Counts} {b : Bits} (hn : good n) (he : exactDepth n)
    {u hor : Time} (hu0 : 0 < u) (hu : u ≤ hor) (a : ℤ) (l : Ordered.Offers) (bp : ℝ) :
    |WithBot.unbotD 0 (BelowMeas.gLeftBot n b u a hor l bp)| ≤
      2 * cAbBound n b hor l a bp + ∑ y ∈ bxGL n hor l a, l0Val n b hor y := by
  classical
  have hfin := BelowMeas.gLeftBot_range_finite (b := b) hn u hor a l bp
  have hne : (Set.range (fun y =>
      PriceSample.shiftArr (fAb n b u a hor l bp) (labAb n b u a hor l bp) y +
        PassBefore.hMaxB n b u y)).Nonempty := Set.range_nonempty _
  have hmem := Set.Nonempty.csSup_mem hne hfin
  obtain ⟨y0, hy0⟩ := hmem
  change PriceSample.shiftArr (fAb n b u a hor l bp) (labAb n b u a hor l bp) y0 +
      PassBefore.hMaxB n b u y0 = BelowMeas.gLeftBot n b u a hor l bp at hy0
  by_cases hP : PriceSample.shiftArr (fAb n b u a hor l bp) (labAb n b u a hor l bp) y0 = ⊥
  · have hgb : BelowMeas.gLeftBot n b u a hor l bp = ⊥ := by
      rw [← hy0, hP, WithBot.bot_add]
    have hu0' : WithBot.unbotD 0 (BelowMeas.gLeftBot n b u a hor l bp) = 0 := by
      rw [hgb]; rfl
    have hCf := cAbBound_nonneg (b := b) hn he hor l a bp
    have hS := l0Sum_nonneg (b := b) hn he hor (bxGL n hor l a)
    rw [hu0', abs_zero]
    linarith
  · have hy0Bx : y0 ∈ bxGL n hor l a := by
      unfold bxGL
      exact shiftArr_mem_box_fin (S_fin := gConeBox n hor l ∪ ({a - 1, a, a + 1} : Finset ℤ))
        (fun z hz => fAb_sup_fin hn hu l a bp hz) hP
    have hsh := abs_unbotD_shiftArr_le (F := fAb n b u a hor l bp)
      (lab := labAb n b u a hor l bp) y0
    have hf1 := fAb_unbot_abs_le (b := b) hn he hu l a bp y0
    have hf2 := fAb_unbot_abs_le (b := b) hn he hu l a bp (y0 + 1)
    have hh := hMaxB_unbot_bounds (b := b) hn he hu0 hu y0
    have hS := l0_le_sum (b := b) hn he hor (bxGL n hor l a) hy0Bx
    rw [← hy0]
    have hA := abs_unbotD_add_le
      (PriceSample.shiftArr (fAb n b u a hor l bp) (labAb n b u a hor l bp) y0)
      (PassBefore.hMaxB n b u y0)
    have hHabs : |WithBot.unbotD 0 (PassBefore.hMaxB n b u y0)| ≤ l0Val n b hor y0 := by
      rw [abs_of_nonneg hh.1]; exact hh.2
    linarith

end TetrominoDeposition.Exchange.PriceIdentity
