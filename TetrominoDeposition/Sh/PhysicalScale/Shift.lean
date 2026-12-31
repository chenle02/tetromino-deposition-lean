/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofShift.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Data

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Modulus

open Cell Endgame Function Cell.PhysicalScaleRatio Cell.PhysicalModulus
open scoped ENNReal Classical

lemma measurableSet_slab_preimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Counts}
    (hM : Clocks P N) (w D : Time) {S : Set (Counts × Marks)}
    (hS : MeasurableSet S) :
    MeasurableSet {ω : Ω | modSlab (N ω) PhysicalScale.M w D ∈ S} :=
  hS.preimage ((measurable_modSlab_pair w D).comp
    (hM.1.prodMk (measurable_const (a := PhysicalScale.M))))

lemma slab_penGood_prob_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N) {v0 t₀ C c : ℝ} {B : ℝ → ℝ}
    (hIP : WindowTail P N v0 B t₀ C c)
    (w D s L : Time) (hsL : s + L ≤ D) (z_c pen : ℝ)
    (hBpos : 0 < B (L : ℝ)) (ht : t₀ ≤ (L : ℝ)) (hpen : 1 ≤ pen) :
    1 - C * Real.exp (-(c * pen)) ≤
      P.real {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqPenGoodRec v0 (B (L : ℝ)) pen z_c s (s + L)} := by
  have ht'D : s + L ≤ D := hsL
  have hgoodae : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event hM] with ω hω
    exact hω.1
  have hae : {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqPenGoodRec v0 (B (L : ℝ)) pen z_c s (s + L)} =ᵐ[P]
      (fun ω => resumeAt (w+s) (N ω, PhysicalScale.M)) ⁻¹' (sqPenGoodRec v0 (B (L : ℝ)) pen z_c 0 L) := by
    filter_upwards [hgoodae] with ω hg
    have hL1 := sqMem_penGoodRec_modSlab_iff hg PhysicalScale.M w D v0 (B (L : ℝ)) pen
      s (s + L) le_self_add ht'D hBpos z_c
    have hrr := ((markedRestart.{0}).1 (w + s)).2 (N ω) hg PhysicalScale.M
    have hr1 : good (resumeAt (w + s) (N ω, PhysicalScale.M)).1 := hrr.1
    have h2 := sqPenGoodRec_mem_iff (n := (resumeAt (w + s) (N ω, PhysicalScale.M)).1)
      (b := (resumeAt (w + s) (N ω, PhysicalScale.M)).2) (v0 := v0) (Bs := B (L : ℝ))
      (pen := pen) (s := (0 : Time)) (t' := L) (z := z_c) hr1 hBpos
    have hright : (ω ∈ (fun ω => resumeAt (w+s) (N ω, PhysicalScale.M)) ⁻¹' (sqPenGoodRec v0 (B (L : ℝ)) pen z_c 0 L)) ↔
        sqPenWinPred (resumeAt (w + s) (N ω, PhysicalScale.M)).1
          (resumeAt (w + s) (N ω, PhysicalScale.M)).2 v0 (B (L : ℝ)) pen 0 L z_c := h2
    rw [hL1, hright]
    have hdur : (((w + (s + L) : Time) : ℝ) - ((w + s : Time) : ℝ)) =
        ((L : ℝ) - ((0 : Time) : ℝ)) := by
      simp only [NNReal.coe_add, NNReal.coe_zero]
      ring
    have hwa : (w + s) + L = w + (s + L) := add_assoc w s L
    have hwq : ∀ x y q : ℤ,
        q ∈ prices (resumeAt (w + s) (N ω, PhysicalScale.M)).1
          (resumeAt (w + s) (N ω, PhysicalScale.M)).2 0 L x y ↔
        q ∈ prices (N ω) PhysicalScale.M (w + s) (w + (s + L)) x y := by
      intro x y q
      rw [prices_restart hg (w + s) L x y q, hwa]
    unfold sqPenWinPred
    rw [hdur]
    constructor
    · intro h x y q hy hq
      exact h x y q hy ((hwq x y q).mp hq)
    · intro h x y q hy hq
      exact h x y q hy ((hwq x y q).mpr hq)
  have hprob_eq : P.real {ω : Ω | modSlab (N ω) PhysicalScale.M w (w + D) ∈
        sqPenGoodRec v0 (B (L : ℝ)) pen z_c s (s + L)} =
      P.real ((fun ω => resumeAt (w+s) (N ω, PhysicalScale.M)) ⁻¹' (sqPenGoodRec v0 (B (L : ℝ)) pen z_c 0 L)) := by
    simp only [measureReal_def]
    rw [measure_congr hae]
  rw [hprob_eq]
  let A := sqPenGoodRec v0 (B (L : ℝ)) pen z_c 0 L
  have hm : MeasurableSet A := sqMeasurableSet_penGoodRec _ _ _ _ _ _
  have hr : Measurable (fun ω => resumeAt (w+s) (N ω, PhysicalScale.M)) :=
    (measurable_resumeAt _).comp (hM.1.prodMk measurable_const)
  have h₁ := record_resume hM (w+s)
  change 1 - _ ≤ P.real ((fun ω => resumeAt (w+s) (N ω, PhysicalScale.M)) ⁻¹' A)
  rw [← map_measureReal_apply hr hm,h₁.map_eq,
    map_measureReal_apply (hM.1.prodMk measurable_const) hm]
  have hm' := hm.preimage (hM.1.prodMk (measurable_const (a := PhysicalScale.M)))
  have hsum := measureReal_add_measureReal_compl (μ := P) hm'
  rw [probReal_univ] at hsum
  have hfail : P.real ((fun ω => (N ω, PhysicalScale.M)) ⁻¹' A)ᶜ ≤ C * Real.exp (-(c*pen)) := by
    refine (real_event_le ?_).trans (hIP L ht z_c pen hpen)
    filter_upwards [search_event hM] with ω hw hbad htest
    exact hbad ((sqPenGoodRec_mem_iff hw.1 hBpos).2 htest.1)
  change 1 - C * Real.exp (-(c * pen)) ≤ P.real ((fun ω => (N ω, PhysicalScale.M)) ⁻¹' A)
  linarith only [hsum,hfail]

end Modulus

end TetrominoDeposition.Sh.PhysicalScale
