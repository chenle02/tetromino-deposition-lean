/-
Le Chen. Countable-family sSup WithBot measurable model.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.PriceModels
public import TetrominoDeposition.Exchange.PriceTable.PosMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

namespace WbMeas

variable {Ω : Type*} [MeasurableSpace Ω] {S : Set Ω}

lemma wb_unbot_le_iff (a : WithBot ℝ) (c : ℝ) :
    WithBot.unbotD 0 a ≤ c ↔ (a = ⊥ ∧ (0:ℝ) ≤ c) ∨ (a ≠ ⊥ ∧ a ≤ (↑c : WithBot ℝ)) := by
  cases a with
  | bot => by_cases hc : (0:ℝ) ≤ c <;> simp [hc]
  | coe ra => simp

def sSupZ {v : ℤ → Ω → WithBot ℝ} (hS : MeasurableSet S)
    (hv : ∀ y : ℤ, WbMeas S (v y))
    (hfin : ∀ ω ∈ S, (Set.range (fun y : ℤ => v y ω)).Finite) :
    WbMeas S (fun ω => sSup (Set.range (fun y : ℤ => v y ω))) := by
  let V (ω : Ω) : Set (WithBot ℝ) := Set.range (fun y : ℤ => v y ω)
  let botS : Set Ω := S ∩ ⋂ y : ℤ, (hv y).botS
  let valR (ω : Ω) : ℝ := if ω ∈ S then WithBot.unbotD 0 (sSup (V ω)) else 0
  have hbotM : MeasurableSet botS := hS.inter (MeasurableSet.iInter fun y => (hv y).bot_meas)
  have hVne (ω : Ω) : (V ω).Nonempty := ⟨_, Set.mem_range_self 0⟩
  have hVbdd (ω : Ω) (hωS : ω ∈ S) : BddAbove (V ω) := (hfin ω hωS).bddAbove
  have hbotP (ω : Ω) (hωS : ω ∈ S) : (sSup (V ω) = ⊥ ↔ ω ∈ botS) := by
    constructor
    · intro hbot
      refine ⟨hωS, Set.mem_iInter.mpr fun y => ?_⟩
      apply (hv y).bot_iff ω hωS |>.mp
      apply le_antisymm _ bot_le
      have hle := le_csSup (hVbdd ω hωS) (Set.mem_range_self y)
      rw [hbot] at hle
      exact hle
    · intro hmem
      apply le_antisymm _ bot_le
      apply csSup_le (hVne ω)
      rintro w ⟨y, rfl⟩
      have hyb' := Set.mem_iInter.mp hmem.2 y
      exact le_of_eq ((hv y).bot_iff ω hωS |>.mpr hyb')
  have hleP (ω : Ω) (hωS : ω ∈ S) (c : ℝ) :
      (sSup (V ω) ≤ (↑c : WithBot ℝ) ↔ ∀ y : ℤ, v y ω ≤ (↑c : WithBot ℝ)) := by
    constructor
    · intro hle y
      exact le_trans (le_csSup (hVbdd ω hωS) (Set.mem_range_self y)) hle
    · intro hall
      apply csSup_le (hVne ω)
      rintro w ⟨y, rfl⟩
      exact hall y
  let LeAll (c : ℝ) : Set Ω := ⋂ y : ℤ, {ω | ω ∈ S ∧ v y ω ≤ (↑c : WithBot ℝ)}
  have hLeM (c : ℝ) : MeasurableSet (LeAll c) :=
    MeasurableSet.iInter fun y => WbMeas.leMeas hS (hv y) (WbMeas.constW c)
  have hLeP (ω : Ω) (hωS : ω ∈ S) (c : ℝ) :
      (sSup (V ω) ≤ (↑c : WithBot ℝ) ↔ ω ∈ LeAll c) := by
    rw [hleP ω hωS c]
    constructor
    · intro h
      exact Set.mem_iInter.mpr fun y => ⟨hωS, h y⟩
    · intro h y
      exact (Set.mem_iInter.mp h y).2
  have hvalM : Measurable valR := by
    apply measurable_of_Iic
    intro c
    have heq : valR ⁻¹' Iic c =
        ((if (0:ℝ) ≤ c then botS else ∅) ∪ (S ∩ (botSᶜ ∩ LeAll c))) ∪
          (if (0:ℝ) ≤ c then Sᶜ else ∅) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      dsimp only [valR]
      by_cases hωS : ω ∈ S
      · simp only [hωS, ite_true, true_and]
        rw [wb_unbot_le_iff]
        by_cases hbot : sSup (V ω) = ⊥
        · have hmBot : ω ∈ botS := (hbotP ω hωS).mp hbot
          by_cases hc : (0:ℝ) ≤ c <;> simp [hbot, hc, hmBot, hωS]
        · have hmnotBot : ω ∉ botS := fun m => hbot ((hbotP ω hωS).mpr m)
          have hsle : (sSup (V ω) ≤ (↑c : WithBot ℝ)) ↔ ω ∈ LeAll c := hLeP ω hωS c
          by_cases hc : (0:ℝ) ≤ c <;> simp [hbot, hc, hmnotBot, hωS, hsle]
      · have hmnotBot : ω ∉ botS := fun m => hωS m.1
        simp [hωS, hmnotBot]
    rw [heq]
    apply MeasurableSet.union
    · apply MeasurableSet.union
      · by_cases hc : (0:ℝ) ≤ c <;> simp [hc, hbotM]
      · exact hS.inter (hbotM.compl.inter (hLeM c))
    · by_cases hc : (0:ℝ) ≤ c <;> simp [hc, hS.compl]
  have hbotIff : ∀ ω ∈ S, (sSup (V ω) = ⊥ ↔ ω ∈ botS) := hbotP
  have hvalEq : ∀ ω ∈ S, WithBot.unbotD 0 (sSup (V ω)) = valR ω := by
    intro ω hωS
    simp [valR, hωS]
  exact { botS := botS, valR := valR, bot_meas := hbotM, val_meas := hvalM,
          bot_iff := hbotIff, val_eq := hvalEq }

end WbMeas

open WbMeas

lemma finSup_eq_bot_iff {ι : Type*} (s : Finset ι) (_hne : s.Nonempty) (f : ι → WithBot ℝ) :
    s.sup f = ⊥ ↔ ∀ i ∈ s, f i = ⊥ := by
  constructor
  · intro hsup i hi
    have hle := Finset.le_sup (f := f) hi
    rw [hsup] at hle
    exact le_antisymm hle bot_le
  · intro hall
    apply le_antisymm _ bot_le
    exact Finset.sup_le (fun i _hi => by rw [hall i _hi])

def reachFinSet (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) : Set ℤ :=
  (⋃ k : Fin l.size, {w : ℤ | passage n (Cell.marks b) r hor w (l.site k) ≠ ⊥}) ∪
    {w : ℤ | passage n (Cell.marks b) r hor w l.j ≠ ⊥}

lemma reachFinSet_finite {n : Counts} {b : Bits} (hn : good n) (hr : r ≤ hor) (l : Ordered.Offers) :
    (reachFinSet n b r hor l).Finite := by
  have hA : (⋃ k : Fin l.size, {w : ℤ | passage n (Cell.marks b) r hor w (l.site k) ≠ ⊥}).Finite := by
    have hUb : (⋃ k ∈ (Set.univ : Set (Fin l.size)), {w : ℤ | passage n (Cell.marks b) r hor w (l.site k) ≠ ⊥}).Finite := by
      apply Set.Finite.biUnion Set.finite_univ
      intro k _
      exact starts_finite hn hr
    simpa using hUb
  have hJ : {w : ℤ | passage n (Cell.marks b) r hor w l.j ≠ ⊥}.Finite := starts_finite hn hr
  exact (by simpa [reachFinSet] using hA.union hJ)

lemma fArr_bot_of_not_mem_reach {n : Counts} {b : Bits} {r hor : Time} (_hn : good n)
    (l : Ordered.Offers) (bp : ℝ) {z : ℤ} (hz : z ∉ reachFinSet n b r hor l) :
    PriceSample.fArr n b r hor l bp z = ⊥ := by
  have hNEfin : (Finset.univ : Finset (Fin l.size)).Nonempty :=
    ⟨(⟨0, l.nonempty⟩ : Fin l.size), Finset.mem_univ _⟩
  unfold reachFinSet at hz
  have hp_k : ∀ k : Fin l.size, PriceSample.pval n b r hor z (l.site k) = ⊥ := by
    intro k
    apply (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr
    by_contra hbot
    apply hz
    exact Or.inl (Set.mem_iUnion.mpr ⟨k, hbot⟩)
  have hdA : PriceSample.dA n b r hor l z = ⊥ := by
    apply (finSup_eq_bot_iff _ hNEfin _).mpr
    intro k _
    rw [WbMeas.add_bot_iff]
    exact Or.inr (hp_k k)
  have hpJ : PriceSample.pval n b r hor z l.j = ⊥ := by
    apply (WbMeas.pval_bot_iff _ _ _ _ _ _).mpr
    by_contra hbot
    apply hz
    exact Or.inr hbot
  have hdJbp : PriceSample.dJ n b r hor l z + (bp : WithBot ℝ) = ⊥ := by
    rw [WbMeas.add_bot_iff]
    exact Or.inl hpJ
  exact (WbMeas.max_bot_iff _ _).mpr ⟨hdA, hdJbp⟩

lemma fArr_support_finite {n : Counts} {b : Bits} (hn : good n) (hr : r ≤ hor)
    (l : Ordered.Offers) (bp : ℝ) :
    {z : ℤ | PriceSample.fArr n b r hor l bp z ≠ ⊥}.Finite := by
  apply (reachFinSet_finite hn hr l).subset
  intro z hz
  by_contra hnot
  exact hz (fArr_bot_of_not_mem_reach hn l bp hnot)

def gValW {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (r hor : Time) (hr : r ≤ hor) (l : Ordered.Offers)
    (bp : ℝ) (lSite : ℤ) {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => sSup (Set.range (fun y : ℤ =>
      PriceSample.shiftArr (PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp))
        (PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
          (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z)) y + PriceSample.hMax (N ω) (B ω) r y))) := by
  let v (y : ℤ) (ω : Ω) : WithBot ℝ :=
    PriceSample.shiftArr (PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp))
      (PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
        (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z)) y + PriceSample.hMax (N ω) (B ω) r y
  have hvW (y : ℤ) : WbMeas S (fun ω => v y ω) :=
    WbMeas.addW (shiftLaunchW hN hB r hor l bp lSite y hS hg)
      (WbMeas.wsW hN hB (t := r) y hS hg).some
  have hfinV : ∀ ω ∈ S, (Set.range (fun y : ℤ => v y ω)).Finite := by
    intro ω hωS
    have hn := hg ω hωS
    have hFfin : {z : ℤ | PriceSample.fArr (N ω) (B ω) r hor l bp z ≠ ⊥}.Finite :=
      fArr_support_finite hn hr l bp
    let Lset : Set ℤ := {z : ℤ |
      PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp) z ≠ ⊥}
    have htrip : ({lSite - 1, lSite, lSite + 1} : Set ℤ).Finite :=
      ((Set.finite_singleton (lSite + 1)).insert (lSite)).insert (lSite - 1)
    have hLsub : Lset ⊆ {z : ℤ | PriceSample.fArr (N ω) (B ω) r hor l bp z ≠ ⊥} ∪
        ({lSite - 1, lSite, lSite + 1} : Set ℤ) := by
      intro z hz
      change PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp) z ≠ ⊥ at hz
      by_contra hout
      have h1 : z ≠ lSite := by intro he; apply hout; simp [he]
      have h2a : z ≠ lSite - 1 := by
        intro he
        apply hout
        simp [he]
      have h2b : z ≠ lSite + 1 := by
        intro he
        apply hout
        simp [he]
      have h2 : ¬ (z = lSite - 1 ∨ z = lSite + 1) := fun hm => hm.elim h2a h2b
      have hFz : PriceSample.fArr (N ω) (B ω) r hor l bp z = ⊥ := by
        by_contra hne
        apply hout
        exact Or.inl hne
      have hLA : PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp) z =
          PriceSample.fArr (N ω) (B ω) r hor l bp z := by
        simp [PriceSample.launchArr, h1, h2a, h2b]
      exact hz (by rw [hLA]; exact hFz)
    have hLfin : Lset.Finite := (hFfin.union htrip).subset hLsub
    let Sset : Set ℤ := {y : ℤ |
      PriceSample.shiftArr (PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp))
        (PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
          (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z)) y ≠ ⊥}
    have hSsub : Sset ⊆ Lset ∪ ((fun z : ℤ => z - 1) '' Lset) := by
      intro y hy
      change PriceSample.shiftArr _ _ y ≠ ⊥ at hy
      by_contra hout
      have hLA1 : PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp) y = ⊥ := by
        by_contra hne
        apply hout
        exact Or.inl hne
      have hLA2 : PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp) (y + 1) = ⊥ := by
        by_contra hne
        apply hout
        apply Or.inr
        exact ⟨y + 1, hne, by ring⟩
      have hsh : PriceSample.shiftArr
          (PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp))
          (PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
            (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z)) y = ⊥ := by
        unfold PriceSample.shiftArr
        by_cases c1 : PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
            (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z) y = some true <;>
          by_cases c2 : PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
            (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z) (y + 1) = some true <;>
            simp [c1, c2, hLA1, hLA2]
      exact hy hsh
    have hSfin : Sset.Finite := (hLfin.union (hLfin.image (fun z : ℤ => z - 1))).subset hSsub
    have hVsubS : {y : ℤ | v y ω ≠ ⊥} ⊆ Sset := by
      intro y hy
      change v y ω ≠ ⊥ at hy
      by_contra hout
      have hsh : PriceSample.shiftArr
          (PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp))
          (PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
            (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z)) y = ⊥ := by
        by_contra hne
        exact hout hne
      apply hy
      dsimp only [v]
      rw [WbMeas.add_bot_iff]
      exact Or.inl hsh
    have hsub : Set.range (fun y : ℤ => v y ω) ⊆
        insert ⊥ ((fun y : ℤ => v y ω) '' Sset) := by
      rintro w ⟨y, rfl⟩
      by_cases hy : y ∈ Sset
      · exact Set.mem_insert_iff.mpr (Or.inr ⟨y, hy, rfl⟩)
      · have hvbot : v y ω = ⊥ := by
          by_contra hne
          exact hy (hVsubS hne)
        change v y ω ∈ _
        rw [hvbot]
        exact Set.mem_insert_iff.mpr (Or.inl rfl)
    exact ((hSfin.image (fun y => v y ω)).insert ⊥).subset hsub
  exact WbMeas.sSupZ hS hvW hfinV

end TetrominoDeposition.Exchange.PriceTable
