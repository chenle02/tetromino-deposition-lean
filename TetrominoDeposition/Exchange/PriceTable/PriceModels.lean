/-
Le Chen. Fixed-time models for launched arrays and label shifts.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.WbMeasExt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

def launchArrW {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (r hor : Time) (l : Ordered.Offers) (bp : ℝ)
    (lSite y : ℤ) {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp) y) := by
  have hF : ∀ z : ℤ, WbMeas S (fun ω => PriceSample.fArr (N ω) (B ω) r hor l bp z) :=
    fun z => WbMeas.fArrW hN hB r hor l bp z hS hg
  by_cases h1 : y = lSite
  · subst h1
    exact WbMeas.congr (WbMeas.addW (hF y) (WbMeas.constW 1))
      (fun ω hωS => by simp [PriceSample.launchArr])
  · by_cases h2 : y = lSite - 1 ∨ y = lSite + 1
    · exact WbMeas.congr (WbMeas.maxW (hF y) (hF lSite))
        (fun ω hωS => by simp [PriceSample.launchArr, h1, h2])
    · exact WbMeas.congr (hF y) (fun ω hωS => by simp [PriceSample.launchArr, h1, h2])

lemma launchLabMeas {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (r hor : Time) (l : Ordered.Offers) (bp : ℝ)
    (lSite y : ℤ) (bv : Bool) {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
      (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z) y = some bv} := by
  have hLab : ∀ (z : ℤ) (b0 : Bool), MeasurableSet
      {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) r hor l bp z = some b0} := by
    intro z b0
    cases b0
    · exact labJ_set_meas hN hB r hor l bp z hS hg
    · exact labA_set_meas hN hB r hor l bp z hS hg
  by_cases hconst : y = lSite - 1 ∨ y = lSite + 1
  · let C : Set Ω := {ω | ω ∈ S ∧ PriceSample.fArr (N ω) (B ω) r hor l bp y <
      PriceSample.fArr (N ω) (B ω) r hor l bp lSite}
    have hC : MeasurableSet C := WbMeas.ltMeas hS
      (WbMeas.fArrW hN hB r hor l bp y hS hg) (WbMeas.fArrW hN hB r hor l bp lSite hS hg)
    have hL := hLab lSite bv
    have hY := hLab y bv
    have hset : {ω | ω ∈ S ∧ PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
        (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z) y = some bv} =
        ((C ∩ {ω | PriceSample.labAt (N ω) (B ω) r hor l bp lSite = some bv}) ∪
        (S ∩ (Cᶜ ∩ {ω | PriceSample.labAt (N ω) (B ω) r hor l bp y = some bv}))) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      by_cases hωS : ω ∈ S <;> by_cases hltc : PriceSample.fArr (N ω) (B ω) r hor l bp y <
        PriceSample.fArr (N ω) (B ω) r hor l bp lSite <;>
        simp [PriceSample.launchLab, hconst, C, hωS, hltc]
    rw [hset]
    apply MeasurableSet.union
    · have he : C ∩ {ω | PriceSample.labAt (N ω) (B ω) r hor l bp lSite = some bv} =
        C ∩ {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) r hor l bp lSite = some bv} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hωS : ω ∈ S <;> simp [C, hωS]
      rw [he]
      exact hC.inter hL
    · have he : S ∩ (Cᶜ ∩ {ω | PriceSample.labAt (N ω) (B ω) r hor l bp y = some bv}) =
        S ∩ (Cᶜ ∩ {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) r hor l bp y = some bv}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
        by_cases hωS : ω ∈ S <;> simp [C, hωS]
      rw [he]
      exact hS.inter (hC.compl.inter hY)
  · have he : {ω | ω ∈ S ∧ PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
        (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z) y = some bv} =
        {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) r hor l bp y = some bv} := by
      ext ω
      simp [PriceSample.launchLab, hconst]
    rw [he]
    exact hLab y bv

def shiftLaunchW {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (r hor : Time) (l : Ordered.Offers) (bp : ℝ)
    (lSite y : ℤ) {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.shiftArr
      (PriceSample.launchArr lSite (PriceSample.fArr (N ω) (B ω) r hor l bp))
      (PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
        (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z)) y) := by
  let labF := fun (ω : Ω) (z : ℤ) => PriceSample.launchLab lSite
    (PriceSample.fArr (N ω) (B ω) r hor l bp) (fun w => PriceSample.labAt (N ω) (B ω) r hor l bp w) z
  have hC1 : MeasurableSet ({ω | labF ω y = some true} ∩ S) := by
    have he : ({ω | labF ω y = some true} ∩ S) =
      {ω | ω ∈ S ∧ PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
        (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z) y = some true} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [he]
    exact launchLabMeas hN hB r hor l bp lSite y true hS hg
  have hC2 : MeasurableSet ({ω | labF ω (y + 1) = some true} ∩ S) := by
    have he : ({ω | labF ω (y + 1) = some true} ∩ S) =
      {ω | ω ∈ S ∧ PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
        (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z) (y + 1) = some true} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [he]
    exact launchLabMeas hN hB r hor l bp lSite (y + 1) true hS hg
  have hFA1 := launchArrW hN hB r hor l bp lSite y hS hg
  have hFA2 := launchArrW hN hB r hor l bp lSite (y + 1) hS hg
  have i1 := WbMeas.iteW hC1 hS (WbMeas.botW (S := S)) hFA1
  have i2 := WbMeas.iteW hC2 hS hFA2 (WbMeas.botW (S := S))
  exact WbMeas.congr (WbMeas.maxW i1 i2) (fun ω hωS => by
    by_cases hc1 : PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
        (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z) y = some true <;>
      by_cases hc2 : PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) r hor l bp)
        (fun z => PriceSample.labAt (N ω) (B ω) r hor l bp z) (y + 1) = some true <;>
        simp [PriceSample.shiftArr, Set.mem_ofPred_eq, labF, hc1, hc2])

end TetrominoDeposition.Exchange.PriceTable
