/-
Le Chen. Joint measurability of rightmost winner positions posA and posJ on a moving
clock window cut r(ω) = Real.toNNReal (rfun ω).
-/
module

public import TetrominoDeposition.Exchange.PriceTable.PosMeas
public import TetrominoDeposition.Exchange.PriceTable.JointArith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

section PosJoint

variable {X : Type*} [MeasurableSpace X] {N : X → Counts} {B : X → Bits}
    {rfun : X → ℝ} {hor : Time} {horReal : ℝ} {l : Ordered.Offers} {S : Set X}

lemma winSiteAJ_meas (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) (w : ℤ) :
    MeasurableSet {x | x ∈ S ∧ w ∈ PriceSample.winSitesA (N x) (B x) hor l (Real.toNNReal (rfun x))} := by
  have heq : {x | x ∈ S ∧ w ∈ PriceSample.winSitesA (N x) (B x) hor l (Real.toNNReal (rfun x))} =
      ⋃ (k : Fin l.size), ⋃ (y : ℤ), {x | x ∈ S ∧
        (((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval (N x) (B x) 0 (Real.toNNReal (rfun x)) y w +
          PriceSample.pval (N x) (B x) (Real.toNNReal (rfun x)) hor w (l.site k)) =
        PriceSample.mABot (N x) (B x) hor l} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxS, k, y, he⟩
      exact ⟨k, y, hxS, he⟩
    · rintro ⟨k, y, hxS, he⟩
      exact ⟨hxS, k, y, he⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro y
  have wmL : WbMeas S (fun x =>
      ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval (N x) (B x) 0 (Real.toNNReal (rfun x)) y w +
        PriceSample.pval (N x) (B x) (Real.toNNReal (rfun x)) hor w (l.site k)) :=
    WbMeas.addW (WbMeas.addW (WbMeas.constW (l.offer k))
      (pvalLWindowJ hN hB hrfun y w hS hg))
      (pvalRWindowJ hN hB hrfun hor horReal hhor hhr0 w (l.site k) hS hg)
  exact WbMeas.eqMeas hS wmL (WbMeas.mABotW hN hB hor l hS hg)

lemma winSiteJJ_meas (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) (w : ℤ) :
    MeasurableSet {x | x ∈ S ∧ w ∈ PriceSample.winSitesJ (N x) (B x) hor l (Real.toNNReal (rfun x))} := by
  have heq : {x | x ∈ S ∧ w ∈ PriceSample.winSitesJ (N x) (B x) hor l (Real.toNNReal (rfun x))} =
      ⋃ (y : ℤ), {x | x ∈ S ∧
        (PriceSample.pval (N x) (B x) 0 (Real.toNNReal (rfun x)) y w +
          PriceSample.pval (N x) (B x) (Real.toNNReal (rfun x)) hor w l.j) =
        PriceSample.mJBot (N x) (B x) hor l} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxS, y, he⟩
      exact ⟨y, hxS, he⟩
    · rintro ⟨y, hxS, he⟩
      exact ⟨hxS, y, he⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro y
  have wmL : WbMeas S (fun x =>
      PriceSample.pval (N x) (B x) 0 (Real.toNNReal (rfun x)) y w +
        PriceSample.pval (N x) (B x) (Real.toNNReal (rfun x)) hor w l.j) :=
    WbMeas.addW (pvalLWindowJ hN hB hrfun y w hS hg)
      (pvalRWindowJ hN hB hrfun hor horReal hhor hhr0 w l.j hS hg)
  exact WbMeas.eqMeas hS wmL (WbMeas.mJBotW hN hB hor l hS hg)

lemma posAeq_meas (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hrs_le : ∀ x ∈ S, Real.toNNReal (rfun x) ≤ hor)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) (m : ℤ) :
    MeasurableSet {x | x ∈ S ∧ PriceSample.posA (N x) (B x) hor l (Real.toNNReal (rfun x)) = m} := by
  apply sSupInt_eq_meas hS
  · intro x hx
    exact winSitesA_nonempty_of_good (hg x hx) (hrs_le x hx) l
  · intro x hx
    exact (winSitesA_finite_of_good (hg x hx) (hrs_le x hx) l).bddAbove
  · exact winSiteAJ_meas hN hB hrfun hhor hhr0 hS hg

lemma posJeq_meas (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hrs_le : ∀ x ∈ S, Real.toNNReal (rfun x) ≤ hor)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) (m : ℤ) :
    MeasurableSet {x | x ∈ S ∧ PriceSample.posJ (N x) (B x) hor l (Real.toNNReal (rfun x)) = m} := by
  apply sSupInt_eq_meas hS
  · intro x hx
    exact winSitesJ_nonempty_of_good (hg x hx) (hrs_le x hx) l
  · intro x hx
    exact (winSitesJ_finite_of_good (hg x hx) (hrs_le x hx) l).bddAbove
  · exact winSiteJJ_meas hN hB hrfun hhor hhr0 hS hg

lemma posAeq_posJeq_meas (hN : Measurable N) (hB : Measurable B) (hrfun : Measurable rfun)
    (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (hrs_le : ∀ x ∈ S, Real.toNNReal (rfun x) ≤ hor)
    (hS : MeasurableSet S) (hg : ∀ x ∈ S, Graphical.good (N x)) :
    MeasurableSet {x | x ∈ S ∧
      PriceSample.posA (N x) (B x) hor l (Real.toNNReal (rfun x)) =
        PriceSample.posJ (N x) (B x) hor l (Real.toNNReal (rfun x))} := by
  apply sSupInt_eq2_meas hS
  · intro x hx
    exact winSitesA_nonempty_of_good (hg x hx) (hrs_le x hx) l
  · intro x hx
    exact (winSitesA_finite_of_good (hg x hx) (hrs_le x hx) l).bddAbove
  · exact winSiteAJ_meas hN hB hrfun hhor hhr0 hS hg
  · intro x hx
    exact winSitesJ_nonempty_of_good (hg x hx) (hrs_le x hx) l
  · intro x hx
    exact (winSitesJ_finite_of_good (hg x hx) (hrs_le x hx) l).bddAbove
  · exact winSiteJJ_meas hN hB hrfun hhor hhr0 hS hg

end PosJoint

end TetrominoDeposition.Exchange.PriceTable
