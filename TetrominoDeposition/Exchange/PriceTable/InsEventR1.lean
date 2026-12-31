/-
Le Chen. Joint measurability of insEvent on subsets where the cut clock time is
positive, bounded by hor, and ring-free in the original counts.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.InsertModels
public import TetrominoDeposition.Exchange.PriceTable.PosJoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

namespace InsR1

def rfunOf (horReal : ℝ) {X : Type*} (ofn : X → Cut) (x : X) : ℝ := horReal - (ofn x).1

lemma rfunOf_meas {X : Type*} [MeasurableSpace X] (horReal : ℝ) {ofn : X → Cut}
    (hofn : Measurable ofn) : Measurable (rfunOf horReal ofn) := by
  unfold rfunOf
  fun_prop

lemma sSup_eq_meas_of_forall {X : Type*} [MeasurableSpace X] {S : Set X}
    (hS : MeasurableSet S) {Z : X → Set ℤ}
    (hne : ∀ x ∈ S, (Z x).Nonempty) (hBdd : ∀ x ∈ S, BddAbove (Z x))
    (hmem : ∀ w : ℤ, MeasurableSet {x | x ∈ S ∧ w ∈ Z x}) (mf : X → ℤ)
    (hmf : Measurable mf) :
    MeasurableSet {x | x ∈ S ∧ sSup (Z x) = mf x} := by
  have heq : {x | x ∈ S ∧ sSup (Z x) = mf x} =
      ⋃ m : ℤ, ({x | x ∈ S ∧ mf x = m} ∩ {x | x ∈ S ∧ sSup (Z x) = m}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hxS, he⟩
      exact ⟨mf x, ⟨hxS, rfl⟩, ⟨hxS, he⟩⟩
    · rintro ⟨m, ⟨hxS1, hmf1⟩, ⟨-, hs⟩⟩
      exact ⟨hxS1, hs.trans hmf1.symm⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro m
  apply MeasurableSet.inter
  · exact hS.inter (by simpa using hmf (measurableSet_singleton m))
  · exact sSupInt_eq_meas hS hne hBdd hmem m

lemma toNNReal_le_toNNReal_of_le {a b : ℝ} (hab : a ≤ b) :
    Real.toNNReal a ≤ Real.toNNReal b := by
  apply Real.toNNReal_le_toNNReal
  exact hab

variable {X : Type*} [MeasurableSpace X] {Ncl : X → Counts} {Bcl : X → Bits}
    {hor : Time} {horReal : ℝ} {l : Ordered.Offers} {ofn : X → Cut} {S : Set X}

lemma insEvent_zf_meas_on_S (hNcl : Measurable Ncl) (hBcl : Measurable Bcl)
    (horReal_pos : 0 ≤ horReal) (hhor : (hor : ℝ) = horReal)
    (hofn : Measurable ofn) (hS : MeasurableSet S)
    (hgood : ∀ x ∈ S, Graphical.good (Ncl x))
    (hr0 : ∀ x ∈ S, 0 < horReal - (ofn x).1)
    (hrle : ∀ x ∈ S, Real.toNNReal (horReal - (ofn x).1) ≤ hor)
    (hno : ∀ x ∈ S, ∀ a : ℤ, ¬ Graphical.ring (Ncl x) a (Real.toNNReal (horReal - (ofn x).1)))
    (zf : X → ℤ) (hzf : Measurable zf) :
    MeasurableSet {x | x ∈ S ∧
      PriceSample.insEvent (Ncl x) (Bcl x) hor horReal l (ofn x) (zf x)} := by
  have hrfun : Measurable (rfunOf horReal ofn) := rfunOf_meas horReal hofn
  have hzA : Measurable (fun x : X => (ofn x).2) := measurable_snd.comp hofn
  have hzA1 : Measurable (fun x : X => (ofn x).2 + 1) := hzA.add_const 1
  have hN' : Measurable (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf) :=
    InsertSys.insCounts_meas hNcl hrfun hzf
  have hB' : Measurable (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf) :=
    InsertSys.insBitsSur_meas hNcl hBcl hrfun hzf
  have hgood' : ∀ x ∈ S, Graphical.good (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x) := by
    intro x hxS
    have hu_pos : (0 : Time) < Real.toNNReal (rfunOf horReal ofn x) :=
      Real.toNNReal_pos.mpr (hr0 x hxS)
    exact InsertChain.good_addRing (hgood x hxS) hu_pos (hno x hxS)
  have hB_eq (x : X) (hxS : x ∈ S) :
      InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x =
        Ages.Insert.addBit (zf x) (Ncl x (zf x) (Real.toNNReal (horReal - (ofn x).1))) true (Bcl x) :=
    InsertSys.insBitsSur_eq_of_good (Ncl := Ncl) (Bcl := Bcl)
      (rfun := rfunOf horReal ofn) (zf := zf) (hgood x hxS)
  have hN_eq (x : X) : InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x =
      Ages.Insert.addRing (zf x) (Real.toNNReal (horReal - (ofn x).1)) (Ncl x) := rfl
  have hPA : MeasurableSet {x | x ∈ S ∧
      PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
        (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
        hor l (Real.toNNReal (rfunOf horReal ofn x)) = (ofn x).2} := by
    have h0 := sSup_eq_meas_of_forall (Z := fun x =>
      PriceSample.winSitesA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
        (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
        hor l (Real.toNNReal (rfunOf horReal ofn x))) hS
      (fun x hx => winSitesA_nonempty_of_good (hgood' x hx) (hrle x hx) l)
      (fun x hx => (winSitesA_finite_of_good (hgood' x hx) (hrle x hx) l).bddAbove)
      (winSiteAJ_meas (l := l) hN' hB' hrfun hhor horReal_pos hS hgood')
      (fun x : X => (ofn x).2) hzA
    simpa only [PriceSample.posA] using h0
  have hPJ : MeasurableSet {x | x ∈ S ∧
      PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
        (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
        hor l (Real.toNNReal (rfunOf horReal ofn x)) = (ofn x).2 + 1} := by
    have h0 := sSup_eq_meas_of_forall (Z := fun x =>
      PriceSample.winSitesJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
        (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
        hor l (Real.toNNReal (rfunOf horReal ofn x))) hS
      (fun x hx => winSitesJ_nonempty_of_good (hgood' x hx) (hrle x hx) l)
      (fun x hx => (winSitesJ_finite_of_good (hgood' x hx) (hrle x hx) l).bddAbove)
      (winSiteJJ_meas (l := l) hN' hB' hrfun hhor horReal_pos hS hgood')
      (fun x : X => (ofn x).2 + 1) hzA1
    simpa only [PriceSample.posJ] using h0
  have hM (e q : ℚ) : MeasurableSet {x : X | x ∈ S ∧
      ((horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)) → (0 < (q : ℝ)) →
        ((q : ℝ) < horReal - (ofn x).1) →
        PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
            (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
            hor l (Real.toNNReal (q : ℝ)) =
          PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
            (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
            hor l (Real.toNNReal (q : ℝ)))} := by
    let Dq : Set X := {x | x ∈ S ∧ ((horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)) ∧
      ((0 < (q : ℝ)) ∧ (q : ℝ) < horReal - (ofn x).1))}
    have hDq : MeasurableSet Dq := by
      have h1 : MeasurableSet {x : X | horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)} :=
        measurableSet_lt (hrfun.sub measurable_const) measurable_const
      have h2 : MeasurableSet {x : X | (0:ℝ) < (q : ℝ)} := by
        by_cases h : (0:ℝ) < (q : ℝ) <;> simp [h]
      have h3 : MeasurableSet {x : X | (q : ℝ) < horReal - (ofn x).1} :=
        measurableSet_lt measurable_const hrfun
      have hbig : MeasurableSet ((S ∩ {x : X | horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)}) ∩
          ({x : X | (0:ℝ) < (q : ℝ)} ∩ {x : X | (q : ℝ) < horReal - (ofn x).1})) :=
        (hS.inter h1).inter (h2.inter h3)
      rw [show Dq = (S ∩ {x : X | horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)}) ∩
          ({x : X | (0:ℝ) < (q : ℝ)} ∩ {x : X | (q : ℝ) < horReal - (ofn x).1}) by
        ext x; simp only [Dq, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto]
      exact hbig
    by_cases hsqhor : Real.toNNReal (q : ℝ) ≤ hor
    · have hgDq : ∀ x ∈ Dq, Graphical.good (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x) :=
        fun x hx => hgood' x hx.1
      have hE : MeasurableSet {x | x ∈ Dq ∧
          PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
              (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
              hor l (Real.toNNReal (q : ℝ)) =
            PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
              (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
              hor l (Real.toNNReal (q : ℝ))} :=
        posEq_meas hN' hB' hor l (Real.toNNReal (q : ℝ)) hsqhor hDq hgDq
      have heq : {x : X | x ∈ S ∧
          ((horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)) → (0 < (q : ℝ)) →
            ((q : ℝ) < horReal - (ofn x).1) →
            PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
                (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
                hor l (Real.toNNReal (q : ℝ)) =
              PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
                (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
                hor l (Real.toNNReal (q : ℝ)))} =
          (S ∩ Dqᶜ) ∪ {x | x ∈ Dq ∧
            PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
                (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
                hor l (Real.toNNReal (q : ℝ)) =
              PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
                (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
                hor l (Real.toNNReal (q : ℝ))} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Dq]
        by_cases hxS : x ∈ S
        · simp only [hxS, true_and]
          tauto
        · simp [hxS]
      rw [heq]
      exact (hS.inter hDq.compl).union hE
    · have hDe : Dq = ∅ := by
        ext x
        simp only [Dq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxS, h1, h2, h3⟩
        have hsqle : Real.toNNReal (q : ℝ) ≤ hor :=
          le_trans (toNNReal_le_toNNReal_of_le (le_of_lt h3)) (hrle x hxS)
        exact hsqhor hsqle
      have heq : {x : X | x ∈ S ∧
          ((horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)) → (0 < (q : ℝ)) →
            ((q : ℝ) < horReal - (ofn x).1) →
            PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
                (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
                hor l (Real.toNNReal (q : ℝ)) =
              PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
                (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
                hor l (Real.toNNReal (q : ℝ)))} = S := by
        ext x
        simp only [Set.mem_ofPred_eq]
        by_cases hxS : x ∈ S
        · simp only [hxS, true_and, iff_true]
          intro hc1 hc2 hc3
          have hxD : x ∈ Dq := by
            simp only [Dq, Set.mem_ofPred_eq]
            exact ⟨hxS, hc1, hc2, hc3⟩
          rw [hDe] at hxD
          simp at hxD
        · simp [hxS]
      rw [heq]
      exact hS
  have hbigM : MeasurableSet (⋃ e : ℚ, ({x : X | x ∈ S ∧ (0:ℝ) < (e : ℝ)} ∩
      ⋂ q : ℚ, {x : X | x ∈ S ∧
        ((horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)) → (0 < (q : ℝ)) →
          ((q : ℝ) < horReal - (ofn x).1) →
          PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
              (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
              hor l (Real.toNNReal (q : ℝ)) =
            PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
              (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
              hor l (Real.toNNReal (q : ℝ)))})) := by
    apply MeasurableSet.iUnion
    intro e
    apply MeasurableSet.inter
    · have he : MeasurableSet {x : X | (0:ℝ) < (e : ℝ)} := by
        by_cases h : (0:ℝ) < (e : ℝ) <;> simp [h]
      exact hS.inter he
    · exact MeasurableSet.iInter (hM e)
  have heqT : {x | x ∈ S ∧
      PriceSample.insEvent (Ncl x) (Bcl x) hor horReal l (ofn x) (zf x)} =
      ({x | x ∈ S ∧
          PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
            (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
            hor l (Real.toNNReal (rfunOf horReal ofn x)) = (ofn x).2} ∩
        {x | x ∈ S ∧
          PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
            (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
            hor l (Real.toNNReal (rfunOf horReal ofn x)) = (ofn x).2 + 1}) ∩
      (⋃ e : ℚ, ({x : X | x ∈ S ∧ (0:ℝ) < (e : ℝ)} ∩
        ⋂ q : ℚ, {x : X | x ∈ S ∧
          ((horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)) → (0 < (q : ℝ)) →
            ((q : ℝ) < horReal - (ofn x).1) →
            PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
                (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
                hor l (Real.toNNReal (q : ℝ)) =
              PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
                (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
                hor l (Real.toNNReal (q : ℝ)))})) := by
    ext x
    by_cases hxS : x ∈ S
    · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, hxS, true_and]
      have hInsEq : PriceSample.insEvent (Ncl x) (Bcl x) hor horReal l (ofn x) (zf x) ↔
          (PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
              (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
              hor l (Real.toNNReal (rfunOf horReal ofn x)) = (ofn x).2 ∧
           PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
              (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
              hor l (Real.toNNReal (rfunOf horReal ofn x)) = (ofn x).2 + 1 ∧
           ∃ e : ℚ, (0:ℝ) < (e : ℝ) ∧ ∀ q : ℚ,
             ((horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)) → (0 < (q : ℝ)) →
               ((q : ℝ) < horReal - (ofn x).1) →
               PriceSample.posA (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
                   (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
                   hor l (Real.toNNReal (q : ℝ)) =
                 PriceSample.posJ (InsertSys.insCounts Ncl (rfunOf horReal ofn) zf x)
                   (InsertSys.insBitsSur Ncl Bcl (rfunOf horReal ofn) zf x)
                   hor l (Real.toNNReal (q : ℝ)))) := by
        simp only [PriceSample.insEvent]
        have hrt : Real.toNNReal (rfunOf horReal ofn x) =
            Real.toNNReal (horReal - (ofn x).1) := rfl
        rw [hrt, ← hB_eq x hxS, ← hN_eq]
      rw [hInsEq]
      tauto
    · simp [hxS]
  rw [heqT]
  exact (hPA.inter hPJ).inter hbigM

end InsR1

end TetrominoDeposition.Exchange.PriceTable
