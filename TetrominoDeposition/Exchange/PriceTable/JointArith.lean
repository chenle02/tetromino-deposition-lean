/-
Le Chen. Joint WbMeas models for arrival scores, continuation maxima and launch gVal.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.JointPval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

lemma pval_range_finite_L {n : Counts} {b : Bits} (hn : good n) (t : Time) (y : ℤ) :
    (Set.range (fun x : ℤ => PriceSample.pval n b 0 t x y)).Finite := by
  have hP : {x : ℤ | passage n (Cell.marks b) 0 t x y ≠ ⊥}.Finite :=
    starts_finite hn (bot_le : (0 : Time) ≤ t)
  have hsub : Set.range (fun x : ℤ => PriceSample.pval n b 0 t x y) ⊆
      insert ⊥ ((fun x : ℤ => PriceSample.pval n b 0 t x y) ''
        {x : ℤ | passage n (Cell.marks b) 0 t x y ≠ ⊥}) := by
    rintro w ⟨x, rfl⟩
    change PriceSample.pval n b 0 t x y ∈ _
    by_cases hx : passage n (Cell.marks b) 0 t x y = ⊥
    · rw [WbMeas.pval_eq_wbmap, hx]
      simp
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨x, hx, rfl⟩)
  exact ((hP.image _).insert ⊥).subset hsub

def dAJ {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (l : Ordered.Offers) (y : ℤ) {S : Set Ω} (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.dA (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y) := by
  apply WbMeas.congr
    ((WbMeas.finSupW (Finset.univ : Finset (Fin l.size))
      (fun k : Fin l.size => WbMeas.addW (WbMeas.constW (l.offer k : ℝ))
        (pvalRWindowJ hN hB hrfun hor horReal hhor hhr0 y (l.site k) hS hg))).some)
  intro ω _
  rfl

def dJJ {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (l : Ordered.Offers) (y : ℤ) {S : Set Ω} (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.dJ (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l y) :=
  pvalRWindowJ hN hB hrfun hor horReal hhor hhr0 y l.j hS hg

def fArrJ {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (l : Ordered.Offers) {bpf : Ω → ℝ} (hbpf : Measurable bpf)
    (y : ℤ) {S : Set Ω} (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.fArr (N ω) (B ω) (Real.toNNReal (rfun ω)) hor l (bpf ω) y) := by
  apply WbMeas.congr
    (WbMeas.maxW (dAJ hN hB hrfun hor horReal hhor hhr0 l y hS hg)
      (WbMeas.addW (dJJ hN hB hrfun hor horReal hhor hhr0 l y hS hg) (WbMeas.constFun hbpf)))
  intro ω _
  rfl

def hMaxJ {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (y : ℤ) {S : Set Ω} (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.hMax (N ω) (B ω) (Real.toNNReal (rfun ω)) y) := by
  apply WbMeas.congr
    (WbMeas.sSupZ hS (fun x : ℤ => pvalLWindowJ hN hB hrfun x y hS hg)
      (fun ω hω => pval_range_finite_L (hg ω hω) (Real.toNNReal (rfun ω)) y))
  intro ω _
  rfl

lemma reachFinSet_finite_all {n : Counts} {b : Bits} (hn : good n) (r hor : Time)
    (l : Ordered.Offers) : (reachFinSet n b r hor l).Finite := by
  by_cases hr : r ≤ hor
  · exact reachFinSet_finite hn hr l
  · have hle : hor ≤ r := le_of_not_ge hr
    have hP : ∀ y : ℤ, {w : ℤ | passage n (Cell.marks b) r hor w y ≠ ⊥}.Finite := by
      intro y
      apply (Set.finite_singleton y).subset
      intro w hw
      change passage n (Cell.marks b) r hor w y ≠ ⊥ at hw
      rw [passage_le hle w y] at hw
      by_cases hwy : w = y
      · simp [hwy]
      · simp [hwy] at hw
    have hA : (⋃ k : Fin l.size, {w : ℤ | passage n (Cell.marks b) r hor w (l.site k) ≠ ⊥}).Finite := by
      have hUb := Set.Finite.biUnion (s := (Set.univ : Set (Fin l.size))) Set.finite_univ
        (t := fun k => {w : ℤ | passage n (Cell.marks b) r hor w (l.site k) ≠ ⊥})
        (fun k _ => hP (l.site k))
      simpa using hUb
    have hJ : {w : ℤ | passage n (Cell.marks b) r hor w l.j ≠ ⊥}.Finite := hP l.j
    exact hA.union hJ

lemma fArr_support_finite_all {n : Counts} {b : Bits} (hn : good n) (r hor : Time)
    (l : Ordered.Offers) (bp : ℝ) :
    {z : ℤ | PriceSample.fArr n b r hor l bp z ≠ ⊥}.Finite := by
  apply (reachFinSet_finite_all hn r hor l).subset
  intro z hz
  by_contra hnot
  exact hz (fArr_bot_of_not_mem_reach hn l bp hnot)

lemma gVal_range_finite {n : Counts} {b : Bits} (hn : good n) (r hor : Time)
    (l : Ordered.Offers) (bp : ℝ) (lSite : ℤ) :
    (Set.range (fun y : ℤ =>
      PriceSample.shiftArr (PriceSample.launchArr lSite (PriceSample.fArr n b r hor l bp))
        (PriceSample.launchLab lSite (PriceSample.fArr n b r hor l bp)
          (fun z => PriceSample.labAt n b r hor l bp z)) y + PriceSample.hMax n b r y)).Finite := by
  let v (y : ℤ) : WithBot ℝ :=
    PriceSample.shiftArr (PriceSample.launchArr lSite (PriceSample.fArr n b r hor l bp))
      (PriceSample.launchLab lSite (PriceSample.fArr n b r hor l bp)
        (fun z => PriceSample.labAt n b r hor l bp z)) y + PriceSample.hMax n b r y
  have hFfin : {z : ℤ | PriceSample.fArr n b r hor l bp z ≠ ⊥}.Finite :=
    fArr_support_finite_all hn r hor l bp
  let Lset : Set ℤ := {z : ℤ |
    PriceSample.launchArr lSite (PriceSample.fArr n b r hor l bp) z ≠ ⊥}
  have htrip : ({lSite - 1, lSite, lSite + 1} : Set ℤ).Finite :=
    ((Set.finite_singleton (lSite + 1)).insert (lSite)).insert (lSite - 1)
  have hLsub : Lset ⊆ {z : ℤ | PriceSample.fArr n b r hor l bp z ≠ ⊥} ∪
      ({lSite - 1, lSite, lSite + 1} : Set ℤ) := by
    intro z hz
    change PriceSample.launchArr lSite (PriceSample.fArr n b r hor l bp) z ≠ ⊥ at hz
    by_contra hout
    have h1 : z ≠ lSite := by intro he; apply hout; simp [he]
    have h2a : z ≠ lSite - 1 := by intro he; apply hout; simp [he]
    have h2b : z ≠ lSite + 1 := by intro he; apply hout; simp [he]
    have h2 : ¬ (z = lSite - 1 ∨ z = lSite + 1) := fun hm => hm.elim h2a h2b
    have hFz : PriceSample.fArr n b r hor l bp z = ⊥ := by
      by_contra hne
      apply hout
      exact Or.inl hne
    have hLA : PriceSample.launchArr lSite (PriceSample.fArr n b r hor l bp) z =
        PriceSample.fArr n b r hor l bp z := by
      simp [PriceSample.launchArr, h1, h2a, h2b]
    exact hz (by rw [hLA]; exact hFz)
  have hLfin : Lset.Finite := (hFfin.union htrip).subset hLsub
  let Sset : Set ℤ := {y : ℤ |
    PriceSample.shiftArr (PriceSample.launchArr lSite (PriceSample.fArr n b r hor l bp))
      (PriceSample.launchLab lSite (PriceSample.fArr n b r hor l bp)
        (fun z => PriceSample.labAt n b r hor l bp z)) y ≠ ⊥}
  have hSsub : Sset ⊆ Lset ∪ ((fun z : ℤ => z - 1) '' Lset) := by
    intro y hy
    change PriceSample.shiftArr _ _ y ≠ ⊥ at hy
    by_contra hout
    have hLA1 : PriceSample.launchArr lSite (PriceSample.fArr n b r hor l bp) y = ⊥ := by
      by_contra hne
      apply hout
      exact Or.inl hne
    have hLA2 : PriceSample.launchArr lSite (PriceSample.fArr n b r hor l bp) (y + 1) = ⊥ := by
      by_contra hne
      apply hout
      apply Or.inr
      exact ⟨y + 1, hne, by ring⟩
    have hsh : PriceSample.shiftArr
        (PriceSample.launchArr lSite (PriceSample.fArr n b r hor l bp))
        (PriceSample.launchLab lSite (PriceSample.fArr n b r hor l bp)
          (fun z => PriceSample.labAt n b r hor l bp z)) y = ⊥ := by
      unfold PriceSample.shiftArr
      by_cases c1 : PriceSample.launchLab lSite (PriceSample.fArr n b r hor l bp)
          (fun z => PriceSample.labAt n b r hor l bp z) y = some true <;>
        by_cases c2 : PriceSample.launchLab lSite (PriceSample.fArr n b r hor l bp)
          (fun z => PriceSample.labAt n b r hor l bp z) (y + 1) = some true <;>
          simp [c1, c2, hLA1, hLA2]
    exact hy hsh
  have hSfin : Sset.Finite := (hLfin.union (hLfin.image (fun z : ℤ => z - 1))).subset hSsub
  have hVsubS : {y : ℤ | v y ≠ ⊥} ⊆ Sset := by
    intro y hy
    change v y ≠ ⊥ at hy
    by_contra hout
    have hsh : PriceSample.shiftArr
        (PriceSample.launchArr lSite (PriceSample.fArr n b r hor l bp))
        (PriceSample.launchLab lSite (PriceSample.fArr n b r hor l bp)
          (fun z => PriceSample.labAt n b r hor l bp z)) y = ⊥ := by
      by_contra hne
      exact hout hne
    apply hy
    dsimp only [v]
    rw [WbMeas.add_bot_iff]
    exact Or.inl hsh
  have hsub : Set.range v ⊆ insert ⊥ (v '' Sset) := by
    rintro w ⟨y, rfl⟩
    by_cases hy : y ∈ Sset
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨y, hy, rfl⟩)
    · have hvbot : v y = ⊥ := by
        by_contra hne
        exact hy (hVsubS hne)
      change v y ∈ _
      rw [hvbot]
      exact Set.mem_insert_iff.mpr (Or.inl rfl)
  exact ((hSfin.image v).insert ⊥).subset hsub

end TetrominoDeposition.Exchange.PriceTable
