/-
Le Chen. The selected rightmost position selPos is the greatest element of the
single-endpoint winner set at cut r, and equals posJ for y = l.j.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.SelPos

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma pval_le_flow_zero {n : Counts} {b : Bits} (hn : good n) (r : Time) (x' x : ℤ) :
    PriceSample.pval n b 0 r x' x ≤
      ((flow realStep n (marks b) 0 (fun _ => 0) r x : ℝ) : WithBot ℝ) := by
  have hmax := profile_max (b := marks b) (s := 0) (t := r) (y := x) hn
    (fun _ : ℤ => (0 : ℝ))
  by_cases hbot : PriceSample.pval n b 0 r x' x = ⊥
  · rw [hbot]; exact bot_le
  · have hpass : passage n (marks b) 0 r x' x ≠ ⊥ :=
      mt (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hbot
    obtain ⟨q, hq, hqmem⟩ := optimal_weight (b := marks b) (s := (0 : Time)) hn (bot_le : (0 : Time) ≤ r) hpass
    obtain ⟨cs, hcs⟩ := hqmem
    have hr : (cs, x', q) ∈ routes n (marks b) 0 r x := hcs
    have himg : offer (fun _ : ℤ => (0 : ℝ)) (cs, x', q) ∈
        offer (fun _ : ℤ => (0 : ℝ)) '' routes n (marks b) 0 r x := ⟨(cs, x', q), hr, rfl⟩
    have hle := hmax.2 himg
    have hqreal : ((q : ℝ) : WithBot ℝ) ≤
        ((flow realStep n (marks b) 0 (fun _ => 0) r x : ℝ) : WithBot ℝ) := by
      simp only [Cell.offer, zero_add] at hle
      exact_mod_cast hle
    rw [WbMeas.pval_of_passage_eq hq]
    exact hqreal

lemma flow_zero_eq_sMax {n : Counts} {b : Bits} (hn : good n) (r : Time) (x : ℤ) :
    ((flow realStep n (marks b) 0 (fun _ => 0) r x : ℝ) : WithBot ℝ) =
      PriceSample.sMax n b r x := by
  have hmax := profile_max (b := marks b) (s := 0) (t := r) (y := x) hn
    (fun _ : ℤ => (0 : ℝ))
  have hIsG : IsGreatest (Set.range (fun x' => PriceSample.pval n b 0 r x' x))
      ((flow realStep n (marks b) 0 (fun _ => 0) r x : ℝ) : WithBot ℝ) := by
    constructor
    · obtain ⟨p, hp, he⟩ := hmax.1
      have hoffer : offer (fun _ : ℤ => (0 : ℝ)) p = (p.2.2 : ℝ) := by
        simp [Cell.offer]
      have hq : (p.2.2 : ℝ) = flow realStep n (marks b) 0 (fun _ => 0) r x := by
        rw [hoffer] at he
        exact he
      have hmem : p.2.2 ∈ weightsAt n (marks b) 0 r p.2.1 x := ⟨p.1, hp⟩
      have hle := best_weight (b := marks b) (x := p.2.1) (y := x) (q := p.2.2) hn
        (bot_le : (0 : Time) ≤ r) hmem
      have hge : passage n (marks b) 0 r p.2.1 x = ((p.2.2 : ℤ) : WithBot ℤ) := by
        have hpvle := pval_le_flow_zero (b := b) hn r p.2.1 x
        have hle' : passage n (marks b) 0 r p.2.1 x ≤ ((p.2.2 : ℤ) : WithBot ℤ) := by
          cases hpas : passage n (marks b) 0 r p.2.1 x with
          | bot => exact bot_le
          | coe q' =>
            have hpv' : PriceSample.pval n b 0 r p.2.1 x = ((q' : ℝ) : WithBot ℝ) :=
              WbMeas.pval_of_passage_eq hpas
            rw [hpv'] at hpvle
            have hreal : (q' : ℝ) ≤ flow realStep n (marks b) 0 (fun _ => 0) r x := by
              exact_mod_cast hpvle
            have : (q' : ℝ) ≤ (p.2.2 : ℝ) := by rw [hq]; exact hreal
            exact WithBot.coe_le_coe.mpr (by exact_mod_cast this)
        exact le_antisymm hle' hle
      refine ⟨p.2.1, ?_⟩
      dsimp only
      rw [WbMeas.pval_of_passage_eq hge, hq]
    · intro z hz
      obtain ⟨x', rfl⟩ := hz
      exact pval_le_flow_zero hn r x' x
  exact (hIsG.csSup_eq.symm).trans (sMax_isGreatest_of_good hn r x).csSup_eq.symm


/-- Single-endpoint winner set at cut `r` for target `y` and horizon `hor`, in `sMax` form. -/
def wSet1 (n : Counts) (b : Bits) (hor : Time) (y : ℤ) (r : Time) : Set ℤ :=
  {w | PriceSample.sMax n b r w + PriceSample.pval n b r hor w y =
      PriceSample.sMax n b hor y}

lemma wSet1_sum_le_sMax {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (w y : ℤ) :
    PriceSample.sMax n b r w + PriceSample.pval n b r hor w y ≤
      PriceSample.sMax n b hor y := by
  obtain ⟨x, hx⟩ := exists_pval_eq_sMax (b := b) hn r w
  calc
    PriceSample.sMax n b r w + PriceSample.pval n b r hor w y =
        PriceSample.pval n b 0 r x w + PriceSample.pval n b r hor w y := by rw [hx]
    _ ≤ PriceSample.pval n b 0 hor x y :=
        pval_sum_le (b := b) (s := (0 : Time)) hn ((bot_le : (0 : Time) ≤ r)) hrh x w y
    _ ≤ PriceSample.sMax n b hor y := pval_le_sMax (b := b) hn hor x y

lemma wSet1_eq_exists {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (y : ℤ) (w : ℤ) :
    w ∈ wSet1 n b hor y r ↔
      ∃ x : ℤ, PriceSample.pval n b 0 r x w + PriceSample.pval n b r hor w y =
        PriceSample.sMax n b hor y := by
  constructor
  · intro h
    have hmem : w ∈ wSet1 n b hor y r := h
    unfold wSet1 at hmem
    obtain ⟨x, hx⟩ := exists_pval_eq_sMax (b := b) hn r w
    exact ⟨x, by rw [hx]; exact hmem⟩
  · rintro ⟨x, hx⟩
    show PriceSample.sMax n b r w + PriceSample.pval n b r hor w y =
      PriceSample.sMax n b hor y
    apply le_antisymm (wSet1_sum_le_sMax (b := b) hn hrh w y)
    have hle := add_le_add (pval_le_sMax (b := b) hn r x w) (le_refl (PriceSample.pval n b r hor w y))
    rw [hx] at hle
    exact hle

lemma wSet1_eq_winSitesJ {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) :
    wSet1 n b hor l.j r = PriceSample.winSitesJ n b hor l r := by
  ext w
  exact wSet1_eq_exists (b := b) hn hrh l.j w

lemma maxCut_isGreatest {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (y : ℤ) :
    IsGreatest
      (Set.range (fun w : ℤ => PriceSample.sMax n b r w + PriceSample.pval n b r hor w y))
      (PriceSample.sMax n b hor y) := by
  have hneS : PriceSample.sMax n b hor y ≠ ⊥ := sMax_ne_bot_of_good (b := b) (hor := hor) hn y
  constructor
  · obtain ⟨x₀, hx₀⟩ := exists_pval_eq_sMax (b := b) hn hor y
    have hpv0 : PriceSample.pval n b 0 hor x₀ y ≠ ⊥ := by rw [hx₀]; exact hneS
    have hpass0 : passage n (marks b) 0 hor x₀ y ≠ ⊥ :=
      mt (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hpv0
    have hcut := cut_max (b := marks b) (s := (0 : Time)) hn (bot_le : (0 : Time) ≤ r) hrh
      (x := x₀) (y := y)
    obtain ⟨w₀, hw₀⟩ := hcut.1
    dsimp only at hw₀
    have hsum_ne : passage n (marks b) 0 r x₀ w₀ + passage n (marks b) r hor w₀ y ≠ ⊥ := by
      rw [hw₀]; exact hpass0
    have h1 : passage n (marks b) 0 r x₀ w₀ ≠ ⊥ := by
      intro hb; apply hsum_ne; rw [hb]; simp
    have h2 : passage n (marks b) r hor w₀ y ≠ ⊥ := by
      intro hb; apply hsum_ne; rw [hb]; simp
    obtain ⟨a, ha, -⟩ := optimal_weight (b := marks b) (s := (0 : Time)) hn ((bot_le : (0 : Time) ≤ r)) h1
    obtain ⟨d, hd, -⟩ := optimal_weight (b := marks b) (s := r) hn hrh h2
    refine ⟨w₀, ?_⟩
    dsimp only
    apply le_antisymm (wSet1_sum_le_sMax (b := b) hn hrh w₀ y)
    have hadd : PriceSample.pval n b 0 r x₀ w₀ + PriceSample.pval n b r hor w₀ y ≤
        PriceSample.sMax n b r w₀ + PriceSample.pval n b r hor w₀ y :=
      add_le_add (pval_le_sMax (b := b) hn r x₀ w₀) le_rfl
    have pv1 : PriceSample.pval n b 0 r x₀ w₀ = ((a : ℝ) : WithBot ℝ) :=
      WbMeas.pval_of_passage_eq ha
    have pv2 : PriceSample.pval n b r hor w₀ y = ((d : ℝ) : WithBot ℝ) :=
      WbMeas.pval_of_passage_eq hd
    have hpt : passage n (marks b) 0 hor x₀ y = ((a + d : ℤ) : WithBot ℤ) := by
      rw [← hw₀, ha, hd, WithBot.coe_add]
    have pv0 : PriceSample.pval n b 0 hor x₀ y = (((a + d : ℤ) : ℝ) : WithBot ℝ) :=
      WbMeas.pval_of_passage_eq hpt
    calc
      PriceSample.sMax n b hor y = PriceSample.pval n b 0 hor x₀ y := hx₀.symm
      _ = PriceSample.pval n b 0 r x₀ w₀ + PriceSample.pval n b r hor w₀ y := by
          rw [pv0, pv1, pv2, Int.cast_add, WithBot.coe_add]
      _ ≤ _ := hadd
  · intro z hz
    obtain ⟨w, rfl⟩ := hz
    exact wSet1_sum_le_sMax (b := b) hn hrh w y

lemma intCast_le_pval {n : Counts} {b : Bits} (hn : good n) {s t : Time} (hst : s ≤ t)
    {x y z : ℤ} (hz : z ∈ weightsAt n (marks b) s t x y) :
    ((z : ℝ) : WithBot ℝ) ≤ PriceSample.pval n b s t x y := by
  have hb := best_weight (b := marks b) hn hst hz
  cases hpas : passage n (marks b) s t x y with
  | bot => rw [hpas] at hb; simp at hb
  | coe q' =>
    rw [hpas] at hb
    have hle : (z : ℝ) ≤ (q' : ℝ) := by exact_mod_cast WithBot.coe_le_coe.mp hb
    rw [WbMeas.pval_of_passage_eq hpas]
    exact_mod_cast hle

lemma offer_cast_le_sum {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) {y : ℤ} {q : List ℤ × ℤ × ℤ}
    (hq : q ∈ paths n (marks b) r y (Ioc r hor)) :
    ((offer (flow realStep n (marks b) 0 (fun _ => 0) r) q : ℝ) : WithBot ℝ) ≤
      PriceSample.sMax n b r q.2.1 + PriceSample.pval n b r hor q.2.1 y := by
  have hzw : q.2.2 ∈ weightsAt n (marks b) r hor q.2.1 y := ⟨q.1, hq⟩
  have hb := intCast_le_pval (b := b) hn hrh hzw
  have hflow := flow_zero_eq_sMax (b := b) hn r q.2.1
  have hoffer : offer (flow realStep n (marks b) 0 (fun _ => 0) r) q =
      flow realStep n (marks b) 0 (fun _ => 0) r q.2.1 + (q.2.2 : ℝ) := rfl
  rw [hoffer]
  have hcast : (((flow realStep n (marks b) 0 (fun _ => 0) r q.2.1 + (q.2.2 : ℝ) : ℝ)) : WithBot ℝ) =
      ((flow realStep n (marks b) 0 (fun _ => 0) r q.2.1 : ℝ) : WithBot ℝ) + ((q.2.2 : ℝ) : WithBot ℝ) :=
    WithBot.coe_add _ _
  rw [hcast, hflow]
  exact add_le_add le_rfl hb

lemma exists_paths_offer_eq {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (y w : ℤ)
    (hne : PriceSample.sMax n b r w + PriceSample.pval n b r hor w y ≠ ⊥) :
    ∃ q ∈ paths n (marks b) r y (Ioc r hor), q.2.1 = w ∧
      ((offer (flow realStep n (marks b) 0 (fun _ => 0) r) q : ℝ) : WithBot ℝ) =
        PriceSample.sMax n b r w + PriceSample.pval n b r hor w y := by
  have hp2 : PriceSample.pval n b r hor w y ≠ ⊥ :=
    fun hp0 => hne ((WbMeas.add_bot_iff _ _).mpr (Or.inr hp0))
  have hpass : passage n (marks b) r hor w y ≠ ⊥ :=
    mt (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hp2
  obtain ⟨d, hd, ⟨cs, hcs⟩⟩ := optimal_weight (b := marks b) (s := r) hn hrh hpass
  refine ⟨(cs, w, d), hcs, rfl, ?_⟩
  have hoffer : offer (flow realStep n (marks b) 0 (fun _ => 0) r) ((cs, w, d)) =
      flow realStep n (marks b) 0 (fun _ => 0) r w + (d : ℝ) := rfl
  rw [hoffer, WithBot.coe_add, flow_zero_eq_sMax (b := b) hn r w]
  congr 1
  exact (WbMeas.pval_of_passage_eq hd).symm

lemma selPos_isGreatest_wSet1 {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (y : ℤ) :
    IsGreatest (wSet1 n b hor y r) (selPos n b hor r y) := by
  have hmax := maxCut_isGreatest (b := b) hn hrh y
  have hneS : PriceSample.sMax n b hor y ≠ ⊥ := sMax_ne_bot_of_good (b := b) (hor := hor) hn y
  have hsel := (Cell.parentSelection.2 n hn b 0 hor (fun _ => 0) false (fun _ => true)).2
    r hor (bot_le : (0 : Time) ≤ r) hrh le_rfl (Ioc r hor) Ioo_subset_Ioc_self Subset.rfl y
  dsimp only at hsel
  obtain ⟨hp, hopt⟩ := hsel
  have hsMax_eq : ((offer (flow realStep n (marks b) 0 (fun _ => 0) r)
      (selected n (rParents n b hor) (Ioc r hor) y) : ℝ) : WithBot ℝ) =
        PriceSample.sMax n b hor y := by
    apply le_antisymm
    · exact le_trans (offer_cast_le_sum (b := b) hn hrh hp) (hmax.2 (Set.mem_range_self _))
    · obtain ⟨w₀, hw₀⟩ := hmax.1
      dsimp only at hw₀
      have hne₀ : PriceSample.sMax n b r w₀ + PriceSample.pval n b r hor w₀ y ≠ ⊥ := by
        rw [hw₀]; exact hneS
      obtain ⟨q₀, hq₀, -, hoff₀⟩ := exists_paths_offer_eq (b := b) hn hrh y w₀ hne₀
      have hle := (hopt q₀ hq₀).1
      have hleW : ((offer (flow realStep n (marks b) 0 (fun _ => 0) r) q₀ : ℝ) : WithBot ℝ) ≤
          ((offer (flow realStep n (marks b) 0 (fun _ => 0) r)
            (selected n (rParents n b hor) (Ioc r hor) y) : ℝ) : WithBot ℝ) := by
        exact_mod_cast hle
      rw [hoff₀] at hleW
      exact le_trans (le_of_eq hw₀.symm) hleW
  constructor
  · show PriceSample.sMax n b r (selected n (rParents n b hor) (Ioc r hor) y).2.1 +
      PriceSample.pval n b r hor (selected n (rParents n b hor) (Ioc r hor) y).2.1 y =
        PriceSample.sMax n b hor y
    have hsum : PriceSample.sMax n b hor y ≤
        PriceSample.sMax n b r (selected n (rParents n b hor) (Ioc r hor) y).2.1 +
          PriceSample.pval n b r hor (selected n (rParents n b hor) (Ioc r hor) y).2.1 y := by
      rw [← hsMax_eq]
      exact offer_cast_le_sum (b := b) hn hrh hp
    exact le_antisymm (hmax.2 (Set.mem_range_self _)) hsum
  · intro w hw
    have hweq : PriceSample.sMax n b r w + PriceSample.pval n b r hor w y =
        PriceSample.sMax n b hor y := hw
    have hne₀ : PriceSample.sMax n b r w + PriceSample.pval n b r hor w y ≠ ⊥ := by
      rw [hweq]; exact hneS
    obtain ⟨q, hq, hqw, hoffq⟩ := exists_paths_offer_eq (b := b) hn hrh y w hne₀
    have heqW : ((offer (flow realStep n (marks b) 0 (fun _ => 0) r) q : ℝ) : WithBot ℝ) =
        ((offer (flow realStep n (marks b) 0 (fun _ => 0) r)
          (selected n (rParents n b hor) (Ioc r hor) y) : ℝ) : WithBot ℝ) := by
      rw [hoffq, hweq, hsMax_eq]
    have heqR : offer (flow realStep n (marks b) 0 (fun _ => 0) r) q =
        offer (flow realStep n (marks b) 0 (fun _ => 0) r)
          (selected n (rParents n b hor) (Ioc r hor) y) := by
      exact_mod_cast heqW
    have hle := (((hopt q hq).2 heqR) rfl).1 rfl
    rw [← hqw]
    exact hle

lemma selPos_eq_posJ {n : Counts} {b : Bits} (hn : good n) {hor r : Time}
    (hrh : r ≤ hor) (l : Ordered.Offers) :
    selPos n b hor r l.j = PriceSample.posJ n b hor l r := by
  have hg := selPos_isGreatest_wSet1 (b := b) hn hrh l.j
  rw [wSet1_eq_winSitesJ hn hrh l] at hg
  unfold PriceSample.posJ
  exact hg.csSup_eq.symm

end TetrominoDeposition.Exchange.PriceIdentity

