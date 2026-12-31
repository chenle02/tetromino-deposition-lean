/-
Le Chen. Joint measurability of insEvent on subsets with non-positive real cut clock
(r = 0) on good clocks. The extra launch sits at clock time 0, outside (0, hor].
-/
module

public import TetrominoDeposition.Exchange.PriceTable.InsEventR1
public import TetrominoDeposition.Exchange.PriceTable.InsertRouteEq

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

namespace InsR0

variable {X : Type*} [MeasurableSpace X] {Ncl : X → Counts} {Bcl : X → Bits}
    {hor : Time} {horReal : ℝ} {l : Ordered.Offers} {ofn : X → Cut} {S : Set X}

lemma insEvent_meas_at_zero (hNcl : Measurable Ncl) (hBcl : Measurable Bcl)
    (hofn : Measurable ofn) (hS : MeasurableSet S)
    (hgood : ∀ x ∈ S, Graphical.good (Ncl x))
    (hr0 : ∀ x ∈ S, horReal - (ofn x).1 ≤ 0) (zIns : ℤ) :
    MeasurableSet {x | x ∈ S ∧
      PriceSample.insEvent (Ncl x) (Bcl x) hor horReal l (ofn x) zIns} := by
  let N'R (x : X) : Counts := Ages.Insert.addRing zIns (0 : Time) (Ncl x)
  let B'R (x : X) : Bits := Ages.Insert.addBit zIns 0 true (Bcl x)
  have hN' : Measurable N'R := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro t
    dsimp only [N'R, Ages.Insert.addRing]
    have h1 : Measurable (fun x : X => Ncl x i t) :=
      (measurable_pi_apply t).comp ((measurable_pi_apply i).comp hNcl)
    have hC : MeasurableSet {x : X | i = zIns ∧ (0:Time) ≤ t} := by
      by_cases h : i = zIns ∧ (0:Time) ≤ t <;> simp [h]
    exact h1.add (Measurable.ite hC measurable_const measurable_const)
  have hB' : Measurable B'R := by
    apply Measurable.of_eval
    intro p
    dsimp only [B'R, Ages.Insert.addBit]
    have hBp : Measurable (fun x : X => Bcl x p) := (measurable_pi_apply p).comp hBcl
    have hBp1 : Measurable (fun x : X => Bcl x (p.1, p.2 - 1)) :=
      (measurable_pi_apply (p.1, p.2 - 1)).comp hBcl
    have hC0 : MeasurableSet {x : X | p.1 = zIns} := by
      by_cases h : p.1 = zIns <;> simp [h]
    have hC2 : MeasurableSet {x : X | p.2 = 0} := by
      by_cases h : p.2 = 0 <;> simp [h]
    have hC1 : MeasurableSet {x : X | p.2 < 0} := by simp
    exact Measurable.ite hC0 (Measurable.ite hC1 hBp (Measurable.ite hC2 measurable_const hBp1)) hBp
  have hp0 : ∀ x ∈ S, ∀ a y : ℤ,
      PriceSample.pval (N'R x) (B'R x) 0 0 a y =
        PriceSample.pval (Ncl x) (Bcl x) 0 0 a y := by
    intro x hx a y
    simp only [WbMeas.pval_eq_wbmap, passage_le le_rfl]
  have hp1 : ∀ x ∈ S, ∀ a y : ℤ,
      PriceSample.pval (N'R x) (B'R x) 0 hor a y =
        PriceSample.pval (Ncl x) (Bcl x) 0 hor a y := by
    intro x hx a y
    have hn0 : Ncl x zIns 0 = 0 := ((hgood x hx).1 zIns).1
    have hEq := InsertRouteEq.pval_eq_of_avoid (n := Ncl x) (b := Bcl x) (z := zIns)
      (u := (0 : Time)) (hn := (hgood x hx).1) (s := (0 : Time)) (t := hor) a y
      (by intro v hv; exact ⟨hv.1, ne_of_gt hv.1⟩)
      (by intro v hv w hw; exact ⟨hw.1, le_of_lt (lt_of_lt_of_le hw.2 hv.2)⟩)
    dsimp only [N'R, B'R]
    rw [← hn0]
    exact hEq
  have hmA : ∀ x ∈ S, PriceSample.mABot (N'R x) (B'R x) hor l =
      PriceSample.mABot (Ncl x) (Bcl x) hor l := by
    intro x hx
    have hsM : ∀ i : ℤ, PriceSample.sMax (N'R x) (B'R x) hor i =
        PriceSample.sMax (Ncl x) (Bcl x) hor i := by
      intro i
      unfold PriceSample.sMax
      exact congrArg sSup (congrArg Set.range (funext fun y => hp1 x hx y i))
    unfold PriceSample.mABot
    apply Finset.sup_congr rfl
    intro k _
    rw [hsM]
  have hmJ : ∀ x ∈ S, PriceSample.mJBot (N'R x) (B'R x) hor l =
      PriceSample.mJBot (Ncl x) (Bcl x) hor l := by
    intro x hx
    have hsM (i : ℤ) : PriceSample.sMax (N'R x) (B'R x) hor i =
        PriceSample.sMax (Ncl x) (Bcl x) hor i := by
      unfold PriceSample.sMax
      exact congrArg sSup (congrArg Set.range (funext fun y => hp1 x hx y i))
    unfold PriceSample.mJBot
    exact hsM l.j
  have hwinA : ∀ x ∈ S, PriceSample.winSitesA (N'R x) (B'R x) hor l 0 =
      PriceSample.winSitesA (Ncl x) (Bcl x) hor l 0 := by
    intro x hx
    unfold PriceSample.winSitesA
    ext w
    simp only [Set.mem_ofPred_eq]
    apply exists_congr
    intro k
    apply exists_congr
    intro y
    rw [hp0 x hx, hp1 x hx, hmA x hx]
  have hwinJ : ∀ x ∈ S, PriceSample.winSitesJ (N'R x) (B'R x) hor l 0 =
      PriceSample.winSitesJ (Ncl x) (Bcl x) hor l 0 := by
    intro x hx
    unfold PriceSample.winSitesJ
    ext w
    simp only [Set.mem_ofPred_eq]
    apply exists_congr
    intro y
    rw [hp0 x hx, hp1 x hx, hmJ x hx]
  have hposA : ∀ x ∈ S, PriceSample.posA (N'R x) (B'R x) hor l 0 =
      PriceSample.posA (Ncl x) (Bcl x) hor l 0 := by
    intro x hx
    unfold PriceSample.posA
    rw [hwinA x hx]
  have hposJ : ∀ x ∈ S, PriceSample.posJ (N'R x) (B'R x) hor l 0 =
      PriceSample.posJ (Ncl x) (Bcl x) hor l 0 := by
    intro x hx
    unfold PriceSample.posJ
    rw [hwinJ x hx]
  have hrs_le : ∀ x ∈ S, (0 : Time) ≤ hor := fun x _ => bot_le
  have hPA_orig : MeasurableSet {x | x ∈ S ∧
      PriceSample.posA (Ncl x) (Bcl x) hor l 0 = (ofn x).2} := by
    have h0 := InsR1.sSup_eq_meas_of_forall (Z := fun x => PriceSample.winSitesA (Ncl x) (Bcl x) hor l 0)
      hS
      (fun x hx => winSitesA_nonempty_of_good (hgood x hx) (hrs_le x hx) l)
      (fun x hx => (winSitesA_finite_of_good (hgood x hx) (hrs_le x hx) l).bddAbove)
      (fun w => winSiteA_meas hNcl hBcl hor l 0 w hS hgood)
      (fun x : X => (ofn x).2) (measurable_snd.comp hofn)
    simpa only [PriceSample.posA] using h0
  have hPJ_orig : MeasurableSet {x | x ∈ S ∧
      PriceSample.posJ (Ncl x) (Bcl x) hor l 0 = (ofn x).2 + 1} := by
    have h0 := InsR1.sSup_eq_meas_of_forall (Z := fun x => PriceSample.winSitesJ (Ncl x) (Bcl x) hor l 0)
      hS
      (fun x hx => winSitesJ_nonempty_of_good (hgood x hx) (hrs_le x hx) l)
      (fun x hx => (winSitesJ_finite_of_good (hgood x hx) (hrs_le x hx) l).bddAbove)
      (fun w => winSiteJ_meas hNcl hBcl hor l 0 w hS hgood)
      (fun x : X => (ofn x).2 + 1) ((measurable_snd.comp hofn).add_const 1)
    simpa only [PriceSample.posJ] using h0
  have heqT : {x | x ∈ S ∧
      PriceSample.insEvent (Ncl x) (Bcl x) hor horReal l (ofn x) zIns} =
      {x | x ∈ S ∧ PriceSample.posA (Ncl x) (Bcl x) hor l 0 = (ofn x).2} ∩
      {x | x ∈ S ∧ PriceSample.posJ (Ncl x) (Bcl x) hor l 0 = (ofn x).2 + 1} := by
    ext x
    by_cases hxS : x ∈ S
    · have hrt : Real.toNNReal (horReal - (ofn x).1) = (0 : Time) :=
        Real.toNNReal_of_nonpos (hr0 x hxS)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hxS, true_and]
      simp only [PriceSample.insEvent]
      have hn0 : Ncl x zIns 0 = 0 := ((hgood x hxS).1 zIns).1
      rw [hrt, hn0]
      have hIns_iff : (PriceSample.posA (N'R x) (B'R x) hor l 0 = (ofn x).2 ∧
          PriceSample.posJ (N'R x) (B'R x) hor l 0 = (ofn x).2 + 1 ∧
          ∃ e : ℚ, (0:ℝ) < (e : ℝ) ∧ ∀ q : ℚ,
            (horReal - (ofn x).1 - (e : ℝ) < (q : ℝ)) → 0 < (q : ℝ) →
              ((q : ℝ) < horReal - (ofn x).1) →
              PriceSample.posA (N'R x) (B'R x) hor l (Real.toNNReal (q : ℝ)) =
                PriceSample.posJ (N'R x) (B'R x) hor l (Real.toNNReal (q : ℝ))) ↔
          (PriceSample.posA (Ncl x) (Bcl x) hor l 0 = (ofn x).2 ∧
            PriceSample.posJ (Ncl x) (Bcl x) hor l 0 = (ofn x).2 + 1) := by
        have hpa := hposA x hxS
        have hpj := hposJ x hxS
        constructor
        · rintro ⟨h1, h2, -⟩
          rw [hpa] at h1
          rw [hpj] at h2
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          have h1' : PriceSample.posA (N'R x) (B'R x) hor l 0 = (ofn x).2 := by rw [hpa]; exact h1
          have h2' : PriceSample.posJ (N'R x) (B'R x) hor l 0 = (ofn x).2 + 1 := by rw [hpj]; exact h2
          refine ⟨h1', h2', (1 : ℚ), by norm_num, ?_⟩
          intro q hqa hq0 hqr
          have hr := hr0 x hxS
          linarith
      exact hIns_iff
    · simp [hxS]
  rw [heqT]
  exact hPA_orig.inter hPJ_orig

end InsR0

end TetrominoDeposition.Exchange.PriceTable
