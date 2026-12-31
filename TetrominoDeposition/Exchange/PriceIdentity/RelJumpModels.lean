/-
Le Chen. Relative RWbMeas models for list arrivals, labels, continuation maxima,
and the shifted maxima gBot and gLeftBot on a nonmeasurable set G of good clocks.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.RelWbBasic
public import TetrominoDeposition.Exchange.PriceIdentity.LabelBridge
public import TetrominoDeposition.Exchange.PriceIdentity.BelowStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

namespace RelJM

set_option linter.unusedVariables false

variable {X : Type*} [MeasurableSpace X] {G : Set X}
variable {Nf : X → Counts} {Bf : X → Bits} {rfun : X → ℝ}


def shiftArrRW {F : X → ℤ → WithBot ℝ} {lab : X → ℤ → Option Bool}
    (hF : ∀ z, RWbMeas G (fun x => F x z))
    (hLabT : ∀ z, RelMeas G (fun x => lab x z = some true)) (y : ℤ) :
    RWbMeas G (fun x => PriceSample.shiftArr (F x) (lab x) y) := by
  have i1 := (RWbMeas.iteRelW (hLabT y) (RWbMeas.botW (G := G)) (hF y)).some
  have i2 := (RWbMeas.iteRelW (hLabT (y + 1)) (hF (y + 1)) (RWbMeas.botW (G := G))).some
  apply (RWbMeas.maxW i1 i2).congr
  intro x _
  by_cases hc1 : lab x y = some true <;> by_cases hc2 : lab x (y + 1) = some true <;>
    simp [PriceSample.shiftArr, hc1, hc2]

lemma shiftArr_mem_union_box {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} {S_fin : Finset ℤ}
    (hsub : ∀ z, F z ≠ ⊥ → z ∈ S_fin) {y : ℤ}
    (hy : PriceSample.shiftArr F lab y ≠ ⊥) :
    y ∈ S_fin ∪ S_fin.image (fun z => z - 1) := by
  classical
  by_contra hyB
  have hyS : y ∉ S_fin := fun h => hyB (Finset.mem_union_left _ h)
  have hy1S : y + 1 ∉ S_fin := by
    intro h1
    apply hyB
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨y + 1, h1, by ring⟩
  have hFy : F y = ⊥ := by
    by_contra hne
    exact hyS (hsub y hne)
  have hFy1 : F (y + 1) = ⊥ := by
    by_contra hne
    exact hy1S (hsub (y + 1) hne)
  apply hy
  unfold PriceSample.shiftArr
  rw [hFy, hFy1]
  simp

lemma hu_le (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (x : X) (hx : x ∈ G) : (rfun x).toNNReal ≤ hor := by
  have h1 : (((rfun x).toNNReal : Time) : ℝ) ≤ (hor : ℝ) := by
    rw [Real.coe_toNNReal _ (le_of_lt (hrpos x hx)), hhor]
    exact hrle x hx
  exact_mod_cast h1

lemma hu_pos (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (x : X) (hx : x ∈ G) : (0 : Time) < (rfun x).toNNReal :=
  Real.toNNReal_pos.mpr (hrpos x hx)

def pvalRR (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (x0 y0 : ℤ) :
    RWbMeas G (fun x => PriceSample.pval (Nf x) (Bf x) (rfun x).toNNReal hor x0 y0) :=
  RWbMeas.pvalRWindowJ_rel hN hB hrfun hor horReal hhor hhr0 x0 y0 hg

def dARW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (y : ℤ) : RWbMeas G (fun x => PriceSample.dA (Nf x) (Bf x) (rfun x).toNNReal hor l y) := by
  have h := RWbMeas.finSupW (G := G) (Finset.univ : Finset (Fin l.size))
    (fun k : Fin l.size => RWbMeas.addW
      (RWbMeas.wbConstW (((l.offer k : ℝ) : WithBot ℝ)))
      (pvalRR (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y (l.site k)))
  have hw := h.some
  exact hw.congr (fun x _ => rfl)

def dJRW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (y : ℤ) : RWbMeas G (fun x => PriceSample.dJ (Nf x) (Bf x) (rfun x).toNNReal hor l y) :=
  (pvalRR (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y l.j).congr (fun x _ => rfl)

def fArrRW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (bp : ℝ) (y : ℤ) :
    RWbMeas G (fun x => PriceSample.fArr (Nf x) (Bf x) (rfun x).toNNReal hor l bp y) :=
  RWbMeas.maxW (dARW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y)
    (RWbMeas.addW (dJRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y) (RWbMeas.constW bp)) |>.congr (fun x _ => rfl)


def hMaxRW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (y : ℤ) :
    RWbMeas G (fun x => PriceSample.hMax (Nf x) (Bf x) (rfun x).toNNReal y) := by
  have hvals := values_to_rel hN hB hg hrfun
  have hbest := RWbMeas.bestRel
    (f := fun x x0 => passage (Nf x) (marks (Bf x)) 0 (rfun x).toNNReal x0 y)
    (fun x0 v0 => hvals x0 y v0)
  have hw := (RWbMeas.rwbOfDisc hbest).some
  apply hw.congr
  intro x _
  exact (DoubleRing.sMax_eq (Nf x) (Bf x) (rfun x).toNNReal y).symm

lemma bridgeBitRel (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (a : ℤ) :
    RelMeas G (fun x => Bf x (a, leftLim (Nf x a) (rfun x).toNNReal) = true) := by
  have hex : MeasurableSet {x : X |
      ∃ k : ℕ, openCount (Nf x a) (rfun x).toNNReal = k ∧ Bf x (a, k) = true} := by
    have hlv : Measurable fun x => openCount (Nf x a) (rfun x).toNNReal :=
      DoubleRing.left_value hN hrfun a
    have heq : {x : X | ∃ k : ℕ, openCount (Nf x a) (rfun x).toNNReal = k ∧ Bf x (a, k) = true} =
        ⋃ k : ℕ, {x : X | openCount (Nf x a) (rfun x).toNNReal = k} ∩
          {x : X | Bf x (a, k) = true} := by
      ext x; simp
    rw [heq]
    apply MeasurableSet.iUnion
    intro k
    have h1 : MeasurableSet {x : X | openCount (Nf x a) (rfun x).toNNReal = k} :=
      hlv (measurableSet_singleton k)
    have h2 : MeasurableSet {x : X | Bf x (a, k) = true} :=
      ((measurable_pi_apply (a, k)).comp hB) (measurableSet_singleton true)
    exact h1.inter h2
  refine (relMeas_of_set G hex).congr ?_
  intro x hx
  have hgn := hg x hx
  have hopen := open_read (hgn.1 a).1 (hgn.1 a).2.1 (rfun x).toNNReal
  rw [← hopen]
  constructor
  · rintro ⟨k, hk, hb⟩
    rw [hk]
    exact hb
  · intro hb
    exact ⟨_, rfl, hb⟩

def bridgeAtRW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (a y : ℤ) :
    RWbMeas G (fun x => bridgeAt (Nf x) (Bf x) (rfun x).toNNReal a y) := by
  have hb := bridgeBitRel (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a

  have i := (RWbMeas.iteRelW hb (RWbMeas.wbConstW (BelowMeas.brEConst a y))
    (RWbMeas.wbConstW (BelowMeas.brSConst a y))).some
  apply i.congr
  intro x _
  by_cases hm : Bf x (a, leftLim (Nf x a) (rfun x).toNNReal) = true
  · simp [BelowMeas.bridgeAt_by_bit, hm, BelowMeas.brEConst]
  · simp [BelowMeas.bridgeAt_by_bit, hm, BelowMeas.brSConst]

def dAbRW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (a y : ℤ) :
    RWbMeas G (fun x => dAb (Nf x) (Bf x) (rfun x).toNNReal a hor l y) :=
  RWbMeas.maxW (dARW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y)
    (RWbMeas.addW (bridgeAtRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a y)
      (dARW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a)) |>.congr (fun x _ => rfl)

def dJbRW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (a y : ℤ) :
    RWbMeas G (fun x => dJb (Nf x) (Bf x) (rfun x).toNNReal a hor l y) :=
  RWbMeas.maxW (dJRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y)
    (RWbMeas.addW (bridgeAtRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a y)
      (dJRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a)) |>.congr (fun x _ => rfl)

def fAbRW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (a : ℤ) (bp : ℝ) (y : ℤ) :
    RWbMeas G (fun x => fAb (Nf x) (Bf x) (rfun x).toNNReal a hor l bp y) :=
  RWbMeas.maxW (dAbRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a y)
    (RWbMeas.addW (dJbRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a y)
      (RWbMeas.constW bp)) |>.congr (fun x _ => rfl)

lemma labAtTrueRel (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (bp : ℝ) (y : ℤ) :
    RelMeas G (fun x => PriceSample.labAt (Nf x) (Bf x) (rfun x).toNNReal hor l bp y = some true) :=
  (RWbMeas.labValTrueRel (dARW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y)
    (dJRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y) bp).congr
    (fun x _ => by rw [← labAt_eq_labVal])

lemma labAbTrueRel (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (a : ℤ) (bp : ℝ) (y : ℤ) :
    RelMeas G (fun x => labAb (Nf x) (Bf x) (rfun x).toNNReal a hor l bp y = some true) :=
  RWbMeas.labValTrueRel (dAbRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a y)
    (dJbRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a y) bp


lemma beforeRel (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (y x0 : ℤ) (v : ℤ) :
    RelMeas G (fun x => DoubleRing.Before (Nf x) (Bf x) 0 (rfun x).toNNReal y x0 v) := by
  have hbody (p : ℚ) : RelMeas G (fun x =>
      (0 : Time) ≤ Real.toNNReal (p : ℝ) ∧ Real.toNNReal (p : ℝ) < (rfun x).toNNReal ∧
        openCount (Nf x y) (rfun x).toNNReal ≤ Nf x y (Real.toNNReal (p : ℝ)) ∧
        passage (Nf x) (marks (Bf x)) 0 (Real.toNNReal (p : ℝ)) x0 y = (v : WithBot ℤ)) := by
    have c1 : RelMeas G (fun _ : X => (0 : Time) ≤ Real.toNNReal (p : ℝ)) := relMeas_const _
    have c2 : RelMeas G (fun x => Real.toNNReal (p : ℝ) < (rfun x).toNNReal) :=
      (relMeas_of_set G (measurableSet_lt measurable_const
        (continuous_real_toNNReal.measurable.comp hrfun))).congr (fun x _ => Iff.rfl)
    have c3 : RelMeas G (fun x =>
        openCount (Nf x y) (rfun x).toNNReal ≤ Nf x y (Real.toNNReal (p : ℝ))) := by
      have hl : Measurable fun x => openCount (Nf x y) (rfun x).toNNReal :=
        DoubleRing.left_value hN hrfun y
      have hr2 : Measurable fun x => Nf x y (Real.toNNReal (p : ℝ)) :=
        (measurable_pi_apply _).comp (DoubleRing.site_meas hN y)
      exact (relMeas_of_set G (measurableSet_le hl hr2)).congr (fun x _ => Iff.rfl)
    have c4 : RelMeas G (fun x =>
        passage (Nf x) (marks (Bf x)) 0 (Real.toNNReal (p : ℝ)) x0 y = (v : WithBot ℤ)) :=
      values_fixed_rel hN hB hg 0 (Real.toNNReal (p : ℝ)) x0 y (v : WithBot ℤ)
    exact (c1.and (c2.and (c3.and c4))).congr (fun x _ => by tauto)
  have hex := relMeas_ex hbody
  apply hex.congr
  intro x _
  simp only [DoubleRing.Before]

lemma pORel (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (x0 y : ℤ) (v : WithBot ℤ) :
    RelMeas G (fun x => PassBefore.pO (Nf x) (Bf x) 0 (rfun x).toNNReal x0 y = v) := by
  let Zs : X → Set ℤ := fun x =>
    {k : ℤ | DoubleRing.Before (Nf x) (Bf x) 0 (rfun x).toNNReal y x0 k}
  have hZk (k : ℤ) : RelMeas G (fun x => k ∈ Zs x) := by

    have hb := beforeRel (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y x0 k
    exact hb.congr (fun x _ => Iff.rfl)
  have htop := rel_top_value hZk v
  apply htop.congr
  intro x hx
  rw [PassBefore.pO_eq_top_before (hg x hx) (hu_pos (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) x hx) x0 y]

def hMaxBRW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (y : ℤ) :
    RWbMeas G (fun x => PassBefore.hMaxB (Nf x) (Bf x) (rfun x).toNNReal y) := by
  have hbest := RWbMeas.bestRel
    (f := fun x x0 => PassBefore.pO (Nf x) (Bf x) 0 (rfun x).toNNReal x0 y)
    (fun x0 v0 => pORel (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) x0 y v0)
  have hw := (RWbMeas.rwbOfDisc hbest).some
  apply hw.congr
  intro x _
  unfold PassBefore.hMaxB
  exact (DoubleRing.best_eq _).symm

lemma fArr_sup_gConeBox (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (bp : ℝ) (x : X) (hx : x ∈ G) :
    ∀ y, PriceSample.fArr (Nf x) (Bf x) (rfun x).toNNReal hor l bp y ≠ ⊥ →
      y ∈ gConeBox (Nf x) hor l := by
  intro y hy
  by_contra hz
  exact hy (fArr_eq_bot_of_not_mem_gConeBox' (hg x hx)
    (hu_le (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) x hx) l bp hz)

def gBotRW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (bp : ℝ) :
    RWbMeas G (fun x => gBot (Nf x) (Bf x) (rfun x).toNNReal hor l bp) := by
  classical
  have hF : ∀ y, RWbMeas G (fun x =>
      PriceSample.shiftArr (PriceSample.fArr (Nf x) (Bf x) (rfun x).toNNReal hor l bp)
        (PriceSample.labAt (Nf x) (Bf x) (rfun x).toNNReal hor l bp) y) :=
    fun y => shiftArrRW (fArrRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) bp)
      (labAtTrueRel (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) bp) y
  have hH : ∀ y, RWbMeas G (fun x => PriceSample.hMax (Nf x) (Bf x) (rfun x).toNNReal y) :=
    fun y => hMaxRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y
  have hw := gSupRW hF hH
    (fun x hx => ⟨gConeBox (Nf x) hor l ∪ (gConeBox (Nf x) hor l).image (fun z => z - 1),
      fun y hy => shiftArr_mem_union_box
        (S_fin := gConeBox (Nf x) hor l)
        (fArr_sup_gConeBox (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) bp x hx) hy⟩)
  exact hw.congr (fun x _ => rfl)

lemma fAb_sup_box (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (a : ℤ) (bp : ℝ) (x : X) (hx : x ∈ G) :
    ∀ y, fAb (Nf x) (Bf x) (rfun x).toNNReal a hor l bp y ≠ ⊥ →
      y ∈ gConeBox (Nf x) hor l ∪ ({a - 1, a, a + 1} : Finset ℤ) := by
  intro y hy
  by_contra hyB
  have hyG : y ∉ gConeBox (Nf x) hor l := by
    intro h
    apply hyB
    exact Finset.mem_union_left _ h
  have hyt : y ∉ ({a - 1, a, a + 1} : Finset ℤ) := by
    intro h
    apply hyB
    exact Finset.mem_union_right _ h
  have hna : y ≠ a := by
    intro h; apply hyt; simp [h]
  have hnm1 : y ≠ a - 1 := by
    intro h; apply hyt; simp [h]
  have hnp1 : y ≠ a + 1 := by
    intro h; apply hyt; simp [h]
  have hbr : bridgeAt (Nf x) (Bf x) (rfun x).toNNReal a y = ⊥ :=
    BelowMeas.bridgeAt_eq_bot_of_far _ _ _ hna hnm1 hnp1
  have hzFb : PriceSample.fArr (Nf x) (Bf x) (rfun x).toNNReal hor l bp y = ⊥ :=

    fArr_eq_bot_of_not_mem_gConeBox' (hg x hx)
      (hu_le (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) x hx) l bp hyG

  have hdA : PriceSample.dA (Nf x) (Bf x) (rfun x).toNNReal hor l y = ⊥ :=
    (WbMeas.max_bot_iff _ _).mp hzFb |>.1
  have hdJb2 : PriceSample.dJ (Nf x) (Bf x) (rfun x).toNNReal hor l y + (bp : WithBot ℝ) = ⊥ :=
    (WbMeas.max_bot_iff _ _).mp hzFb |>.2
  have hdJ : PriceSample.dJ (Nf x) (Bf x) (rfun x).toNNReal hor l y = ⊥ :=
    (wb_add_bot_iff _ _).mp hdJb2
  apply hy
  simp [fAb, dAb, dJb, hdA, hdJ, hbr]

def gLeftBotRW (hN : Measurable Nf) (hB : Measurable Bf) (hrfun : Measurable rfun) (hg : ∀ x ∈ G, good (Nf x)) (hrpos : ∀ x ∈ G, 0 < rfun x) {hor : Time} {horReal : ℝ} (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal) (hrle : ∀ x ∈ G, rfun x ≤ horReal) (l : Ordered.Offers) (a : ℤ) (bp : ℝ) :
    RWbMeas G (fun x => BelowMeas.gLeftBot (Nf x) (Bf x) (rfun x).toNNReal a hor l bp) := by
  classical
  have hF : ∀ y, RWbMeas G (fun x =>
      PriceSample.shiftArr (fAb (Nf x) (Bf x) (rfun x).toNNReal a hor l bp)
        (labAb (Nf x) (Bf x) (rfun x).toNNReal a hor l bp) y) :=
    fun y => shiftArrRW (fAbRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a bp)
      (labAbTrueRel (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a bp) y
  have hH : ∀ y, RWbMeas G (fun x =>
      PassBefore.hMaxB (Nf x) (Bf x) (rfun x).toNNReal y) :=
    fun y => hMaxBRW (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) y
  have hw := gSupRW hF hH
    (fun x hx =>
      ⟨gConeBox (Nf x) hor l ∪ ({a - 1, a, a + 1} : Finset ℤ) ∪
          (gConeBox (Nf x) hor l ∪ ({a - 1, a, a + 1} : Finset ℤ)).image (fun z => z - 1),
        fun y hy => shiftArr_mem_union_box
          (S_fin := gConeBox (Nf x) hor l ∪ ({a - 1, a, a + 1} : Finset ℤ))
          (fAb_sup_box (hN := hN) (hB := hB) (hrfun := hrfun) (hg := hg) (hrpos := hrpos) (hhor := hhor) (hhr0 := hhr0) (hrle := hrle) (l := l) a bp x hx) hy⟩)
  exact hw.congr (fun x _ => rfl)

end RelJM

set_option linter.unusedVariables true

end TetrominoDeposition.Exchange.PriceIdentity
