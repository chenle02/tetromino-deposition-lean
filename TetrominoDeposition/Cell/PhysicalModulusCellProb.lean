/-
Le Chen. B09 probability bounds for slab-local penGoodRec tests on relative windows (s, s + L]
of modSlab, transferred from IntervalPenalty via the translated window (w + s, w + s + L].
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusBridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

open PhysicalScaleRatio

lemma measurableSet_slab_preimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (w D : Time) {S : Set (Counts × Marks)}
    (hS : MeasurableSet S) :
    MeasurableSet {ω : Ω | modSlab (N ω) (marks (M ω)) w D ∈ S} :=
  hS.preimage ((measurable_modSlab_pair w D).comp
    (hM.1.1.prodMk (marks_meas.comp hM.2.1)))

lemma slab_penGood_prob_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v0 t₀ C c : ℝ} {B : ℝ → ℝ}
    (hIP : IntervalPenalty P N M v0 B t₀ C c)
    (w D s L : Time) (hsL : s + L ≤ D) (z_c pen : ℝ)
    (hBpos : 0 < B (L : ℝ)) (ht : t₀ ≤ (L : ℝ)) (hpen : 1 ≤ pen) :
    1 - C * Real.exp (-(c * pen)) ≤
      P.real {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        penGoodRec v0 (B (L : ℝ)) pen z_c s (s + L)} := by
  have ht'D : s + L ≤ D := hsL
  have hgoodae : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact hω.1
  have hae : {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        penGoodRec v0 (B (L : ℝ)) pen z_c s (s + L)} =ᵐ[P]
      (preResume N M (w + s)) ⁻¹' (penGoodRec v0 (B (L : ℝ)) pen z_c 0 L) := by
    filter_upwards [hgoodae] with ω hg
    have hL1 := mem_penGoodRec_modSlab_iff hg (marks (M ω)) w D v0 (B (L : ℝ)) pen
      s (s + L) le_self_add ht'D hBpos z_c
    have hrr := ((markedRestart.{0}).1 (w + s)).2 (N ω) hg (marks (M ω))
    have hr1 : good (resumeAt (w + s) (N ω, marks (M ω))).1 := hrr.1
    have h2 := penGoodRec_mem_iff (n := (resumeAt (w + s) (N ω, marks (M ω))).1)
      (b := (resumeAt (w + s) (N ω, marks (M ω))).2) (v0 := v0) (Bs := B (L : ℝ))
      (pen := pen) (s := (0 : Time)) (t' := L) (z := z_c) hr1 hBpos
    have hright : (ω ∈ (preResume N M (w + s)) ⁻¹' (penGoodRec v0 (B (L : ℝ)) pen z_c 0 L)) ↔
        penWinPred (resumeAt (w + s) (N ω, marks (M ω))).1
          (resumeAt (w + s) (N ω, marks (M ω))).2 v0 (B (L : ℝ)) pen 0 L z_c := h2
    rw [hL1, hright]
    have hdur : (((w + (s + L) : Time) : ℝ) - ((w + s : Time) : ℝ)) =
        ((L : ℝ) - ((0 : Time) : ℝ)) := by
      simp only [NNReal.coe_add, NNReal.coe_zero]
      ring
    have hwa : (w + s) + L = w + (s + L) := add_assoc w s L
    have hwq : ∀ x y q : ℤ,
        q ∈ weightsAt (resumeAt (w + s) (N ω, marks (M ω))).1
          (resumeAt (w + s) (N ω, marks (M ω))).2 0 L x y ↔
        q ∈ weightsAt (N ω) (marks (M ω)) (w + s) (w + (s + L)) x y := by
      intro x y q
      rw [weightsAt_resume_zero hg (w + s) L x y q, hwa]
    unfold penWinPred
    rw [hdur]
    constructor
    · intro h x y q hy hq
      exact h x y q hy ((hwq x y q).mp hq)
    · intro h x y q hy hq
      exact h x y q hy ((hwq x y q).mpr hq)
  have hprob_eq : P.real {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        penGoodRec v0 (B (L : ℝ)) pen z_c s (s + L)} =
      P.real ((preResume N M (w + s)) ⁻¹' (penGoodRec v0 (B (L : ℝ)) pen z_c 0 L)) := by
    simp only [measureReal_def]
    rw [measure_congr hae]
  rw [hprob_eq]
  exact cellFlowGood_prob_ge hM hIP (w + s) L hBpos ht hpen

end PhysicalModulus

end TetrominoDeposition.Cell
