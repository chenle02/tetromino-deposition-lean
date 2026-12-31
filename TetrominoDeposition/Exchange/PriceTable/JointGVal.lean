/-
Le Chen. Joint models for launch labels, shifted arrays and gVal.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.JointArith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

section JointLab

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    {rfun : Ω → ℝ} {bpf : Ω → ℝ} {hor : Time} {l : Ordered.Offers} {y : ℤ}
    {S : Set Ω}

lemma labA_set_measJ (hrfun : Measurable rfun) (hbpf : Measurable bpf)
    (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hN : Measurable N) (hB : Measurable B) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l
      (bpf ω) y = some true} := by
  have wmA := dAJ hN hB hrfun hor horReal hhor hhr0 l y hS hg
  have wmJbp : WbMeas S (fun ω =>
      PriceSample.dJ (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y + (bpf ω : WithBot ℝ)) :=
    WbMeas.addW (dJJ hN hB hrfun hor horReal hhor hhr0 l y hS hg) (WbMeas.constFun hbpf)
  have wmF := fArrJ hN hB hrfun hor horReal hhor hhr0 l hbpf y hS hg
  have heq : {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l
      (bpf ω) y = some true} =
      {ω | ω ∈ S ∧ PriceSample.fArr (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l (bpf ω) y ≠ ⊥} ∩
      ({ω | ω ∈ S ∧ PriceSample.dA (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y <
        PriceSample.dJ (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y + (bpf ω : WithBot ℝ)})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, PriceSample.labAt]
    by_cases hωS : ω ∈ S
    · by_cases hbot : PriceSample.fArr (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l (bpf ω) y = ⊥ <;>
        by_cases hlt : PriceSample.dA (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y <
          PriceSample.dJ (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y + (bpf ω : WithBot ℝ) <;>
          simp [hbot, hlt, hωS]
    · simp [hωS]
  rw [heq]
  exact (WbMeas.neBotMeas hS wmF).inter (WbMeas.ltMeas hS wmA wmJbp).compl

lemma labJ_set_measJ (hrfun : Measurable rfun) (hbpf : Measurable bpf)
    (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hN : Measurable N) (hB : Measurable B) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l
      (bpf ω) y = some false} := by
  have wmA := dAJ hN hB hrfun hor horReal hhor hhr0 l y hS hg
  have wmJbp : WbMeas S (fun ω =>
      PriceSample.dJ (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y + (bpf ω : WithBot ℝ)) :=
    WbMeas.addW (dJJ hN hB hrfun hor horReal hhor hhr0 l y hS hg) (WbMeas.constFun hbpf)
  have wmF := fArrJ hN hB hrfun hor horReal hhor hhr0 l hbpf y hS hg
  have heq : {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l
      (bpf ω) y = some false} =
      {ω | ω ∈ S ∧ PriceSample.fArr (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l (bpf ω) y ≠ ⊥} ∩
      ({ω | ω ∈ S ∧ PriceSample.dA (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y <
        PriceSample.dJ (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y + (bpf ω : WithBot ℝ)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, PriceSample.labAt]
    by_cases hωS : ω ∈ S
    · by_cases hbot : PriceSample.fArr (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l (bpf ω) y = ⊥ <;>
        by_cases hlt : PriceSample.dA (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y <
          PriceSample.dJ (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y + (bpf ω : WithBot ℝ) <;>
          simp [hbot, hlt, hωS]
    · simp [hωS]
  rw [heq]
  exact (WbMeas.neBotMeas hS wmF).inter (WbMeas.ltMeas hS wmA wmJbp)

def launchArrG {F : Ω → ℤ → WithBot ℝ} (hF : ∀ z, WbMeas S (fun ω => F ω z))
    (lSite z : ℤ) :
    WbMeas S (fun ω => PriceSample.launchArr lSite (F ω) z) := by
  by_cases h1 : z = lSite
  · subst h1
    exact WbMeas.congr (WbMeas.addW (hF z) (WbMeas.constW 1))
      (fun ω hωS => by simp [PriceSample.launchArr])
  · by_cases h2 : z = lSite - 1 ∨ z = lSite + 1
    · exact WbMeas.congr (WbMeas.maxW (hF z) (hF lSite))
        (fun ω hωS => by simp [PriceSample.launchArr, h1, h2])
    · exact WbMeas.congr (hF z) (fun ω hωS => by simp [PriceSample.launchArr, h1, h2])

lemma launchLabMeasG {F : Ω → ℤ → WithBot ℝ} {lab : Ω → ℤ → Option Bool}
    (hF : ∀ z, WbMeas S (fun ω => F ω z))
    (hLab : ∀ (z : ℤ) (b0 : Bool), MeasurableSet {ω | ω ∈ S ∧ lab ω z = some b0})
    (hS : MeasurableSet S) (lSite z : ℤ) (bv : Bool) :
    MeasurableSet {ω | ω ∈ S ∧ PriceSample.launchLab lSite (F ω) (lab ω) z = some bv} := by
  by_cases hconst : z = lSite - 1 ∨ z = lSite + 1
  · let C : Set Ω := {ω | ω ∈ S ∧ F ω z < F ω lSite}
    have hC : MeasurableSet C := WbMeas.ltMeas hS (hF z) (hF lSite)
    have hL := hLab lSite bv
    have hY := hLab z bv
    have hset : {ω | ω ∈ S ∧ PriceSample.launchLab lSite (F ω) (lab ω) z = some bv} =
        ((C ∩ {ω | lab ω lSite = some bv}) ∪
        (S ∩ (Cᶜ ∩ {ω | lab ω z = some bv}))) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      by_cases hωS : ω ∈ S <;> by_cases hltc : F ω z < F ω lSite <;>
        simp [PriceSample.launchLab, hconst, C, hωS, hltc]
    rw [hset]
    apply MeasurableSet.union
    · have he : C ∩ {ω | lab ω lSite = some bv} =
        C ∩ {ω | ω ∈ S ∧ lab ω lSite = some bv} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hωS : ω ∈ S <;> simp [C, hωS]
      rw [he]
      exact hC.inter hL
    · have he : S ∩ (Cᶜ ∩ {ω | lab ω z = some bv}) =
        S ∩ (Cᶜ ∩ {ω | ω ∈ S ∧ lab ω z = some bv}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
        by_cases hωS : ω ∈ S <;> simp [C, hωS]
      rw [he]
      exact hS.inter (hC.compl.inter hY)
  · have he : {ω | ω ∈ S ∧ PriceSample.launchLab lSite (F ω) (lab ω) z = some bv} =
        {ω | ω ∈ S ∧ lab ω z = some bv} := by
      ext ω
      simp [PriceSample.launchLab, hconst]
    rw [he]
    exact hLab z bv

def shiftLaunchG {F : Ω → ℤ → WithBot ℝ} {lab : Ω → ℤ → Option Bool}
    (hF : ∀ z, WbMeas S (fun ω => F ω z))
    (hLab : ∀ (z : ℤ) (b0 : Bool), MeasurableSet {ω | ω ∈ S ∧ lab ω z = some b0})
    (hS : MeasurableSet S) (lSite y : ℤ) :
    WbMeas S (fun ω => PriceSample.shiftArr (PriceSample.launchArr lSite (F ω))
      (PriceSample.launchLab lSite (F ω) (lab ω)) y) := by
  let labF := fun (ω : Ω) (z : ℤ) => PriceSample.launchLab lSite (F ω) (lab ω) z
  have hC1 : MeasurableSet ({ω | labF ω y = some true} ∩ S) := by
    have he : ({ω | labF ω y = some true} ∩ S) =
        {ω | ω ∈ S ∧ labF ω y = some true} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [he]
    exact launchLabMeasG hF hLab hS lSite y true
  have hC2 : MeasurableSet ({ω | labF ω (y + 1) = some true} ∩ S) := by
    have he : ({ω | labF ω (y + 1) = some true} ∩ S) =
        {ω | ω ∈ S ∧ labF ω (y + 1) = some true} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [he]
    exact launchLabMeasG hF hLab hS lSite (y + 1) true
  have hFA1 := launchArrG hF lSite y
  have hFA2 := launchArrG hF lSite (y + 1)
  have i1 := WbMeas.iteW hC1 hS (WbMeas.botW (S := S)) hFA1
  have i2 := WbMeas.iteW hC2 hS hFA2 (WbMeas.botW (S := S))
  exact WbMeas.congr (WbMeas.maxW i1 i2) (fun ω hωS => by
    by_cases hc1 : labF ω y = some true <;>
      by_cases hc2 : labF ω (y + 1) = some true <;>
        simp [PriceSample.shiftArr, Set.mem_ofPred_eq, labF, hc1, hc2])

def gValBotJ {N : Ω → Counts} {B : Ω → Bits} (hN : Measurable N) (hB : Measurable B)
    (hrfun : Measurable rfun) (hbpf : Measurable bpf) (hor : Time) (horReal : ℝ)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (l : Ordered.Offers) (lSite : ℤ)
    (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => sSup (Set.range (fun y : ℤ =>
      PriceSample.shiftArr (PriceSample.launchArr lSite
        (PriceSample.fArr (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l (bpf ω)))
        (PriceSample.launchLab lSite (PriceSample.fArr (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l (bpf ω))
          (fun z => PriceSample.labAt (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l (bpf ω) z)) y +
        PriceSample.hMax (N ω) (B ω) (Real.toNNReal (rfun ω)) y))) := by
  let F : Ω → ℤ → WithBot ℝ := fun ω z =>
    PriceSample.fArr (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l (bpf ω) z
  let lab : Ω → ℤ → Option Bool := fun ω z =>
    PriceSample.labAt (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l (bpf ω) z
  have hF : ∀ z, WbMeas S (fun ω => F ω z) :=
    fun z => fArrJ hN hB hrfun hor horReal hhor hhr0 l hbpf z hS hg
  have hLab : ∀ (z : ℤ) (b0 : Bool), MeasurableSet {ω | ω ∈ S ∧ lab ω z = some b0} := by
    intro z b0
    cases b0
    · exact labJ_set_measJ hrfun hbpf horReal hhor hhr0 hN hB hS hg
    · exact labA_set_measJ hrfun hbpf horReal hhor hhr0 hN hB hS hg
  have hvW (y : ℤ) : WbMeas S (fun ω =>
      PriceSample.shiftArr (PriceSample.launchArr lSite (F ω)) (PriceSample.launchLab lSite (F ω) (lab ω)) y +
        PriceSample.hMax (N ω) (B ω) (Real.toNNReal (rfun ω)) y) :=
    WbMeas.addW (shiftLaunchG hF hLab hS lSite y) (hMaxJ hN hB hrfun y hS hg)
  apply WbMeas.sSupZ hS hvW
  intro ω hωS
  exact gVal_range_finite (hg ω hωS) (Real.toNNReal (rfun ω)) hor l (bpf ω) lSite

end JointLab

end TetrominoDeposition.Exchange.PriceTable
