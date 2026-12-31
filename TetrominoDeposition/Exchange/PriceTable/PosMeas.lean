/-
Le Chen. Fixed-time rightmost winner positions and `meets` measurability (Regular 57).
-/
module

public import TetrominoDeposition.Exchange.PriceTable.WbMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

lemma finset_sup_ne_bot {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ)
    (hne : s.Nonempty) (hf : ∀ i ∈ s, f i ≠ ⊥) : s.sup f ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hne (by simp)
  | insert a s ha ih =>
      by_cases hs : s.Nonempty
      · rw [Finset.sup_insert]
        intro hm
        have := (WbMeas.max_bot_iff (f a) (s.sup f)).mp hm
        exact (hf a (Finset.mem_insert_self a s)) this.1
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst he
        rw [Finset.sup_insert, Finset.sup_empty, max_eq_left bot_le]
        exact hf a (by simp)

lemma sMax_ne_bot_of_good {n : Counts} {b : Bits} {hor : Time} (hn : good n) (x : ℤ) :
    PriceSample.sMax n b hor x ≠ ⊥ := by
  have hst : (0 : Time) ≤ hor := bot_le
  obtain ⟨U, hC, hU⟩ := Cell.passageComposition
  obtain ⟨-, -, -, hmax, -⟩ := (hU n hn (Cell.marks b)).2 0 hor bot_le x
  have hIsG := WbMeas.ws_isGreatest (b := b) hn hst (hmax (fun _ : ℤ => 0))
  have hs : PriceSample.sMax n b hor x = (↑(U n (Cell.marks b) 0 (fun _ : ℤ => 0) hor x) : WithBot ℝ) :=
    hIsG.csSup_eq
  rw [hs]
  exact WithBot.coe_ne_bot

lemma mABot_ne_bot_of_good {n : Counts} {b : Bits} {hor : Time} (hn : good n) (l : Ordered.Offers) :
    PriceSample.mABot n b hor l ≠ ⊥ := by
  apply finset_sup_ne_bot _ _ ⟨(⟨0, l.nonempty⟩ : Fin l.size), Finset.mem_univ _⟩
  intro k _ hb
  exact (WbMeas.add_bot_iff _ _).mp hb |>.elim
    (WithBot.coe_ne_bot) (sMax_ne_bot_of_good hn (l.site k))

lemma mJBot_ne_bot_of_good {n : Counts} {b : Bits} {hor : Time} (hn : good n) (l : Ordered.Offers) :
    PriceSample.mJBot n b hor l ≠ ⊥ :=
  sMax_ne_bot_of_good hn l.j

lemma pval2_ne_bot_of_winA {n : Counts} {b : Bits} {hor s : Time} {l : Ordered.Offers}
    (hn : good n) {w : ℤ} (hw : w ∈ PriceSample.winSitesA n b hor l s) :
    ∃ k : Fin l.size, passage n (Cell.marks b) s hor w (l.site k) ≠ ⊥ := by
  obtain ⟨k, x, heq⟩ := hw
  refine ⟨k, ?_⟩
  intro hbot
  have hpbot : PriceSample.pval n b s hor w (l.site k) = ⊥ :=
    (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hbot
  have hmb : PriceSample.mABot n b hor l = ⊥ := by
    rw [← heq, hpbot]
    exact (WbMeas.add_bot_iff _ _).mpr (Or.inr rfl)
  exact mABot_ne_bot_of_good hn l hmb

lemma pval2_ne_bot_of_winJ {n : Counts} {b : Bits} {hor s : Time} {l : Ordered.Offers}
    (hn : good n) {w : ℤ} (hw : w ∈ PriceSample.winSitesJ n b hor l s) :
    passage n (Cell.marks b) s hor w l.j ≠ ⊥ := by
  obtain ⟨x, heq⟩ := hw
  intro hbot
  have hpbot : PriceSample.pval n b s hor w l.j = ⊥ :=
    (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr hbot
  have hmb : PriceSample.mJBot n b hor l = ⊥ := by
    rw [← heq, hpbot]
    exact (WbMeas.add_bot_iff _ _).mpr (Or.inr rfl)
  exact mJBot_ne_bot_of_good hn l hmb

lemma winSitesA_finite_of_good {n : Counts} {b : Bits} {hor s : Time} (hn : good n)
    (hs : s ≤ hor) (l : Ordered.Offers) : (PriceSample.winSitesA n b hor l s).Finite := by
  let Ufin : Fin l.size → Set ℤ := fun k => {w | passage n (Cell.marks b) s hor w (l.site k) ≠ ⊥}
  have hUb : (⋃ k ∈ (Set.univ : Set (Fin l.size)), Ufin k).Finite := by
    apply Set.Finite.biUnion (Set.finite_univ : (Set.univ : Set (Fin l.size)).Finite)
    intro k _
    exact starts_finite hn hs
  have hU : (⋃ k : Fin l.size, Ufin k).Finite := by simpa using hUb
  apply hU.subset
  intro w hw
  obtain ⟨k, hk⟩ := pval2_ne_bot_of_winA hn hw
  apply Set.mem_iUnion.mpr
  exact ⟨k, hk⟩

lemma winSitesJ_finite_of_good {n : Counts} {b : Bits} {hor s : Time} (hn : good n)
    (hs : s ≤ hor) (l : Ordered.Offers) : (PriceSample.winSitesJ n b hor l s).Finite := by
  apply (starts_finite (b := Cell.marks b) (s := s) (t := hor) (y := l.j) hn hs).subset
  intro w hw
  exact pval2_ne_bot_of_winJ hn hw

lemma winSitesA_nonempty_of_good {n : Counts} {b : Bits} {hor s : Time} (hn : good n)
    (hs : s ≤ hor) (l : Ordered.Offers) : (PriceSample.winSitesA n b hor l s).Nonempty := by
  obtain ⟨U, hC, hU⟩ := Cell.passageComposition
  have hU0spec (y : ℤ) : IsGreatest
      ((fun p : List ℤ × ℤ × ℤ => (0:ℝ) + (p.2.2 : ℝ)) '' routes n (Cell.marks b) 0 hor y)
      (U n (Cell.marks b) 0 (fun _ : ℤ => 0) hor y) := by
    obtain ⟨-, -, -, hmax, -⟩ := (hU n hn (Cell.marks b)).2 0 hor bot_le y
    exact hmax (fun _ : ℤ => (0:ℝ))
  have hNEfin : (Finset.univ : Finset (Fin l.size)).Nonempty :=
    ⟨(⟨0, l.nonempty⟩ : Fin l.size), Finset.mem_univ _⟩
  obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_sup Finset.univ hNEfin
    (fun k => ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k))
  have hIsG := WbMeas.ws_isGreatest (b := b) hn (bot_le : (0 : Time) ≤ hor) (hU0spec (l.site k0))
  obtain ⟨x0, hx0⟩ := hIsG.1
  have hx0' : PriceSample.pval n b 0 hor x0 (l.site k0) =
      (↑(U n (Cell.marks b) 0 (fun _ : ℤ => 0) hor (l.site k0)) : WithBot ℝ) := by
    exact hx0
  have hsmaxU : PriceSample.sMax n b hor (l.site k0) =
      (↑(U n (Cell.marks b) 0 (fun _ : ℤ => 0) hor (l.site k0)) : WithBot ℝ) := hIsG.csSup_eq
  have hsm : PriceSample.sMax n b hor (l.site k0) =
      PriceSample.pval n b 0 hor x0 (l.site k0) := hsmaxU.trans hx0'.symm
  obtain ⟨hfin, -, hcall, -, -⟩ := (hU n hn (Cell.marks b)).2 0 hor bot_le (l.site k0)
  have hcutG := (hcall x0).2.2.2 s ⟨bot_le, hs⟩
  have hcutIs := hcutG.2
  obtain ⟨w, hweq⟩ := hcutIs.1
  dsimp only at hweq
  have hpf_ne : passage n (Cell.marks b) 0 hor x0 (l.site k0) ≠ ⊥ := by
    intro hbot
    have hpv : PriceSample.pval n b 0 hor x0 (l.site k0) = (⊥ : WithBot ℝ) := by
      rw [WbMeas.pval_eq_wbmap, hbot]
      exact WithBot.map_bot _
    rw [← hsm] at hpv
    exact sMax_ne_bot_of_good (b := b) hn (hor := hor) (l.site k0) hpv
  obtain ⟨qfull, hqfull⟩ := WithBot.ne_bot_iff_exists.mp hpf_ne
  have hqfull' : passage n (Cell.marks b) 0 hor x0 (l.site k0) = ↑qfull := hqfull.symm
  rw [hqfull'] at hweq
  have hp1_ne : passage n (Cell.marks b) 0 s x0 w ≠ ⊥ := by
    intro hb
    rw [hb] at hweq
    simp at hweq
  have hp2_ne : passage n (Cell.marks b) s hor w (l.site k0) ≠ ⊥ := by
    intro hb
    rw [hb] at hweq
    simp at hweq
  obtain ⟨q1, hq1⟩ := WithBot.ne_bot_iff_exists.mp hp1_ne
  obtain ⟨q2, hq2⟩ := WithBot.ne_bot_iff_exists.mp hp2_ne
  have hq1' : passage n (Cell.marks b) 0 s x0 w = ↑q1 := hq1.symm
  have hq2' : passage n (Cell.marks b) s hor w (l.site k0) = ↑q2 := hq2.symm
  rw [hq1', hq2'] at hweq
  have hqsum : q1 + q2 = qfull := by
    rw [← WithBot.coe_add, WithBot.coe_eq_coe] at hweq
    exact hweq
  have hmA : PriceSample.mABot n b hor l =
      ((l.offer k0 : ℝ) : WithBot ℝ) + ((qfull : ℝ) : WithBot ℝ) := by
    have hk0' : PriceSample.mABot n b hor l =
        ((l.offer k0 : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k0) := hk0
    rw [hk0', hsm, WbMeas.pval_of_passage_eq hqfull']
  refine ⟨w, k0, x0, ?_⟩
  rw [hmA, WbMeas.pval_of_passage_eq hq1', WbMeas.pval_of_passage_eq hq2']
  rw [add_assoc]
  have hsumR : (q1 : ℝ) + (q2 : ℝ) = (qfull : ℝ) := by exact_mod_cast hqsum
  rw [← WithBot.coe_add, hsumR]

lemma winSitesJ_nonempty_of_good {n : Counts} {b : Bits} {hor s : Time} (hn : good n)
    (hs : s ≤ hor) (l : Ordered.Offers) : (PriceSample.winSitesJ n b hor l s).Nonempty := by
  obtain ⟨U, hC, hU⟩ := Cell.passageComposition
  have hU0spec : IsGreatest
      ((fun p : List ℤ × ℤ × ℤ => (0:ℝ) + (p.2.2 : ℝ)) '' routes n (Cell.marks b) 0 hor l.j)
      (U n (Cell.marks b) 0 (fun _ : ℤ => 0) hor l.j) := by
    obtain ⟨-, -, -, hmax, -⟩ := (hU n hn (Cell.marks b)).2 0 hor bot_le l.j
    exact hmax (fun _ : ℤ => (0:ℝ))
  have hIsG := WbMeas.ws_isGreatest (b := b) hn (bot_le : (0 : Time) ≤ hor) hU0spec
  obtain ⟨x0, hx0⟩ := hIsG.1
  have hx0' : PriceSample.pval n b 0 hor x0 l.j =
      (↑(U n (Cell.marks b) 0 (fun _ : ℤ => 0) hor l.j) : WithBot ℝ) := hx0
  have hsmaxU : PriceSample.sMax n b hor l.j =
      (↑(U n (Cell.marks b) 0 (fun _ : ℤ => 0) hor l.j) : WithBot ℝ) := hIsG.csSup_eq
  have hsm : PriceSample.mJBot n b hor l =
      PriceSample.pval n b 0 hor x0 l.j := by
    show PriceSample.sMax n b hor l.j = _
    exact hsmaxU.trans hx0'.symm
  obtain ⟨hfin, -, hcall, -, -⟩ := (hU n hn (Cell.marks b)).2 0 hor bot_le l.j
  have hcutG := (hcall x0).2.2.2 s ⟨bot_le, hs⟩
  have hcutIs := hcutG.2
  obtain ⟨w, hweq⟩ := hcutIs.1
  dsimp only at hweq
  have hpf_ne : passage n (Cell.marks b) 0 hor x0 l.j ≠ ⊥ := by
    intro hbot
    have hpv : PriceSample.pval n b 0 hor x0 l.j = (⊥ : WithBot ℝ) := by
      rw [WbMeas.pval_eq_wbmap, hbot]
      exact WithBot.map_bot _
    have hmJne := mJBot_ne_bot_of_good (b := b) hn (hor := hor) l
    rw [hsm] at hmJne
    exact hmJne hpv
  obtain ⟨qfull, hqfull⟩ := WithBot.ne_bot_iff_exists.mp hpf_ne
  have hqfull' : passage n (Cell.marks b) 0 hor x0 l.j = ↑qfull := hqfull.symm
  rw [hqfull'] at hweq
  have hp1_ne : passage n (Cell.marks b) 0 s x0 w ≠ ⊥ := by
    intro hb
    rw [hb] at hweq
    simp at hweq
  have hp2_ne : passage n (Cell.marks b) s hor w l.j ≠ ⊥ := by
    intro hb
    rw [hb] at hweq
    simp at hweq
  obtain ⟨q1, hq1⟩ := WithBot.ne_bot_iff_exists.mp hp1_ne
  obtain ⟨q2, hq2⟩ := WithBot.ne_bot_iff_exists.mp hp2_ne
  have hq1' : passage n (Cell.marks b) 0 s x0 w = ↑q1 := hq1.symm
  have hq2' : passage n (Cell.marks b) s hor w l.j = ↑q2 := hq2.symm
  rw [hq1', hq2'] at hweq
  have hqsum : q1 + q2 = qfull := by
    rw [← WithBot.coe_add, WithBot.coe_eq_coe] at hweq
    exact hweq
  have hmJ : PriceSample.mJBot n b hor l = ((qfull : ℝ) : WithBot ℝ) := by
    rw [hsm, WbMeas.pval_of_passage_eq hqfull']
  refine ⟨w, x0, ?_⟩
  rw [hmJ, WbMeas.pval_of_passage_eq hq1', WbMeas.pval_of_passage_eq hq2']
  have hsumR : (q1 : ℝ) + (q2 : ℝ) = (qfull : ℝ) := by exact_mod_cast hqsum
  rw [← WithBot.coe_add, hsumR]

lemma winSiteA_meas {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (hor : Time) (l : Ordered.Offers) (s : Time) (w : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ w ∈ PriceSample.winSitesA (N ω) (B ω) hor l s} := by
  have heq : {ω | ω ∈ S ∧ w ∈ PriceSample.winSitesA (N ω) (B ω) hor l s} =
      ⋃ (k : Fin l.size), ⋃ (x : ℤ), {ω | ω ∈ S ∧
        (((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval (N ω) (B ω) 0 s x w +
          PriceSample.pval (N ω) (B ω) s hor w (l.site k)) =
        PriceSample.mABot (N ω) (B ω) hor l} := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hωS, k, x, heq⟩
      exact ⟨k, x, hωS, heq⟩
    · rintro ⟨k, x, hωS, heq⟩
      exact ⟨hωS, k, x, heq⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro x
  have wmL : WbMeas S (fun ω =>
      ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval (N ω) (B ω) 0 s x w +
        PriceSample.pval (N ω) (B ω) s hor w (l.site k)) :=
    WbMeas.addW (WbMeas.addW (WbMeas.constW (l.offer k))
      (Classical.choice (WbMeas.pvalW_all hN hB 0 s x w hS hg)))
      (Classical.choice (WbMeas.pvalW_all hN hB s hor w (l.site k) hS hg))
  exact WbMeas.eqMeas hS wmL (WbMeas.mABotW hN hB hor l hS hg)

lemma winSiteJ_meas {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (hor : Time) (l : Ordered.Offers) (s : Time) (w : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ w ∈ PriceSample.winSitesJ (N ω) (B ω) hor l s} := by
  have heq : {ω | ω ∈ S ∧ w ∈ PriceSample.winSitesJ (N ω) (B ω) hor l s} =
      ⋃ (x : ℤ), {ω | ω ∈ S ∧
        (PriceSample.pval (N ω) (B ω) 0 s x w +
          PriceSample.pval (N ω) (B ω) s hor w l.j) = PriceSample.mJBot (N ω) (B ω) hor l} := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hωS, x, heq⟩
      exact ⟨x, hωS, heq⟩
    · rintro ⟨x, hωS, heq⟩
      exact ⟨hωS, x, heq⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro x
  have wmL : WbMeas S (fun ω =>
      PriceSample.pval (N ω) (B ω) 0 s x w + PriceSample.pval (N ω) (B ω) s hor w l.j) :=
    WbMeas.addW (Classical.choice (WbMeas.pvalW_all hN hB 0 s x w hS hg))
      (Classical.choice (WbMeas.pvalW_all hN hB s hor w l.j hS hg))
  exact WbMeas.eqMeas hS wmL (WbMeas.mJBotW hN hB hor l hS hg)

lemma sSupInt_eq_meas {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → Set ℤ} {S : Set Ω}
    (hS : MeasurableSet S) (hne : ∀ ω ∈ S, (Z ω).Nonempty)
    (hBdd : ∀ ω ∈ S, BddAbove (Z ω)) (hmem : ∀ w : ℤ, MeasurableSet {ω | ω ∈ S ∧ w ∈ Z ω})
    (m : ℤ) : MeasurableSet {ω | ω ∈ S ∧ sSup (Z ω) = m} := by
  have hG (ω : Ω) (hωS : ω ∈ S) : IsGreatest (Z ω) (sSup (Z ω)) := by
    constructor
    · exact Int.csSup_mem (hne ω hωS) (hBdd ω hωS)
    · intro z hz
      exact le_csSup (hBdd ω hωS) hz
  have hMz (z : ℤ) : MeasurableSet {ω | ω ∈ S ∧ (z ∈ Z ω → z ≤ m)} := by
    by_cases hzm : z ≤ m
    · have he : {ω | ω ∈ S ∧ (z ∈ Z ω → z ≤ m)} = {ω | ω ∈ S} := by
        ext ω
        change ((ω ∈ S ∧ (z ∈ Z ω → z ≤ m)) ↔ ω ∈ S)
        constructor
        · intro h
          exact h.1
        · intro hωS
          exact ⟨hωS, fun _ => hzm⟩
      rw [he]
      exact hS
    · have he : {ω | ω ∈ S ∧ (z ∈ Z ω → z ≤ m)} = S ∩ ({ω | ω ∈ S ∧ z ∈ Z ω})ᶜ := by
        ext ω
        by_cases hωS : ω ∈ S
        · by_cases hzZ : z ∈ Z ω
          · simp [hωS, hzZ, hzm]
          · simp [hωS, hzZ, hzm]
        · simp [hωS]
      rw [he]
      exact hS.inter (hmem z).compl
  have heq : {ω | ω ∈ S ∧ sSup (Z ω) = m} =
      ({ω | ω ∈ S ∧ m ∈ Z ω}) ∩ ⋂ z : ℤ, {ω | ω ∈ S ∧ (z ∈ Z ω → z ≤ m)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    by_cases hωS : ω ∈ S
    · constructor
      · rintro ⟨h1, he⟩
        refine ⟨⟨h1, ?_⟩, fun z => ⟨h1, ?_⟩⟩
        · rw [← he]
          exact (hG ω hωS).1
        · intro hzZ
          have hzle := (hG ω hωS).2 hzZ
          rw [he] at hzle
          exact hzle
      · rintro ⟨⟨h1, hmZ⟩, hall⟩
        refine ⟨h1, ?_⟩
        apply le_antisymm
        · apply csSup_le (hne ω hωS)
          intro z hzZ
          exact (hall z).2 hzZ
        · exact le_csSup (hBdd ω hωS) hmZ
    · constructor
      · intro h
        exact (hωS h.1).elim
      · intro h
        exact (hωS h.1.1).elim
  rw [heq]
  exact (hmem m).inter (MeasurableSet.iInter hMz)

lemma sSupInt_eq2_meas {Ω : Type*} [MeasurableSpace Ω] {Z1 Z2 : Ω → Set ℤ} {S : Set Ω}
    (hS : MeasurableSet S) (hne1 : ∀ ω ∈ S, (Z1 ω).Nonempty)
    (hBdd1 : ∀ ω ∈ S, BddAbove (Z1 ω)) (hmem1 : ∀ w : ℤ, MeasurableSet {ω | ω ∈ S ∧ w ∈ Z1 ω})
    (hne2 : ∀ ω ∈ S, (Z2 ω).Nonempty) (hBdd2 : ∀ ω ∈ S, BddAbove (Z2 ω))
    (hmem2 : ∀ w : ℤ, MeasurableSet {ω | ω ∈ S ∧ w ∈ Z2 ω}) :
    MeasurableSet {ω | ω ∈ S ∧ sSup (Z1 ω) = sSup (Z2 ω)} := by
  have heq : {ω | ω ∈ S ∧ sSup (Z1 ω) = sSup (Z2 ω)} =
      ⋃ m : ℤ, ({ω | ω ∈ S ∧ sSup (Z1 ω) = m} ∩ {ω | ω ∈ S ∧ sSup (Z2 ω) = m}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hωS, he⟩
      exact ⟨sSup (Z1 ω), ⟨hωS, rfl⟩, ⟨hωS, he.symm⟩⟩
    · rintro ⟨m, ⟨hωS1, e1⟩, ⟨hωS2, e2⟩⟩
      exact ⟨hωS1, e1.trans e2.symm⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro m
  exact (sSupInt_eq_meas hS hne1 hBdd1 hmem1 m).inter
    (sSupInt_eq_meas hS hne2 hBdd2 hmem2 m)

lemma posEq_meas {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (hor : Time) (l : Ordered.Offers) (s : Time)
    (hs : s ≤ hor) {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧
      PriceSample.posA (N ω) (B ω) hor l s = PriceSample.posJ (N ω) (B ω) hor l s} := by
  have hfinA := fun ω (hω : ω ∈ S) => winSitesA_finite_of_good (b := B ω) (hg ω hω) hs l
  have hfinJ := fun ω (hω : ω ∈ S) => winSitesJ_finite_of_good (b := B ω) (hg ω hω) hs l
  apply sSupInt_eq2_meas hS
  · intro ω hω
    exact winSitesA_nonempty_of_good (hg ω hω) hs l
  · intro ω hω
    exact (hfinA ω hω).bddAbove
  · exact fun w => winSiteA_meas hN hB hor l s w hS hg
  · intro ω hω
    exact winSitesJ_nonempty_of_good (hg ω hω) hs l
  · intro ω hω
    exact (hfinJ ω hω).bddAbove
  · exact fun w => winSiteJ_meas hN hB hor l s w hS hg

lemma meets_meas {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (horReal : ℝ) (l : Ordered.Offers)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧
      PriceSample.MeetBy (N ω) (B ω) horReal.toNNReal horReal l} := by
  have heq : {ω | ω ∈ S ∧ PriceSample.MeetBy (N ω) (B ω) horReal.toNNReal horReal l} =
      ⋃ q : ℚ, ({_ω : Ω | (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ horReal} ∩
        {ω | ω ∈ S ∧
          PriceSample.posA (N ω) (B ω) horReal.toNNReal l (Real.toNNReal (q : ℝ)) =
            PriceSample.posJ (N ω) (B ω) horReal.toNNReal l (Real.toNNReal (q : ℝ))}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hωS, q, hq1, hq2, hpos⟩
      exact ⟨q, ⟨hq1, hq2⟩, hωS, hpos⟩
    · rintro ⟨q, ⟨hq1, hq2⟩, hωS, hpos⟩
      exact ⟨hωS, q, hq1, hq2, hpos⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro q
  by_cases hq : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ horReal
  · have hguard : ({_ω : Ω | (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ horReal} ∩
        {ω | ω ∈ S ∧
          PriceSample.posA (N ω) (B ω) horReal.toNNReal l (Real.toNNReal (q : ℝ)) =
            PriceSample.posJ (N ω) (B ω) horReal.toNNReal l (Real.toNNReal (q : ℝ))}) =
        {ω | ω ∈ S ∧
          PriceSample.posA (N ω) (B ω) horReal.toNNReal l (Real.toNNReal (q : ℝ)) =
            PriceSample.posJ (N ω) (B ω) horReal.toNNReal l (Real.toNNReal (q : ℝ))} := by
      ext ω
      simp [hq.1, hq.2]
    rw [hguard]
    exact posEq_meas hN hB horReal.toNNReal l (Real.toNNReal (q : ℝ))
      (Real.toNNReal_le_toNNReal hq.2) hS hg
  · have hguard : ({_ω : Ω | (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ horReal} ∩
        {ω | ω ∈ S ∧
          PriceSample.posA (N ω) (B ω) horReal.toNNReal l (Real.toNNReal (q : ℝ)) =
            PriceSample.posJ (N ω) (B ω) horReal.toNNReal l (Real.toNNReal (q : ℝ))}) =
        (∅ : Set Ω) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, -⟩
      exact hq ⟨h1, h2⟩
    rw [hguard]
    exact MeasurableSet.empty

end TetrominoDeposition.Exchange.PriceTable
