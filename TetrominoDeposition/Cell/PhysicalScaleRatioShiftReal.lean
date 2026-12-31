/-
Le Chen. P.real invariance under time shift of window for flow-proxy sets, via IdentDistrib of
the resumed record (markedRestart). Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioBlockMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

/-- Generic transfer: if E is a.e. the preimage under preResume at a of a
measurable record set S, then P.real E equals the P.real of that record set
evaluated on the original record. -/
lemma shift_pre_real_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (a : Time) {S : Set (Counts × Marks)}
    (hSmeas : MeasurableSet S) {E : Set Ω}
    (hE : E =ᵐ[P] (preResume N M a) ⁻¹' S) :
    P.real E = P.real ((fun ω => (N ω, marks (M ω))) ⁻¹' S) := by
  have h1 : P.real E = P.real ((preResume N M a) ⁻¹' S) := measureReal_congr hE
  have hmap := (record_resume_id hM a).measure_mem_eq hSmeas
  have h2 : P.real ((preResume N M a) ⁻¹' S) =
      P.real ((fun ω : Ω => (N ω, marks (M ω))) ⁻¹' S) := by
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal hmap
  exact h1.trans h2

/-- Measurable record proxy of upperMeasSet. -/
def recUpperSet (vr B Mp eps k : ℝ) (s t' : Time) : Set (Counts × Marks) :=
  ⋂ (y : ℤ), {r : Counts × Marks |
    flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * B)) * ((x : ℝ) - y)) t' y ≤
        ((t' : ℝ) - (s : ℝ)) * vr + Mp * B + eps * |(y : ℝ)| / (k * B) ∧
    flow realStep r.1 r.2 s (fun x : ℤ => (1 / (2 * B)) * ((y : ℝ) - (x : ℝ))) t' y ≤
        ((t' : ℝ) - (s : ℝ)) * vr + Mp * B + eps * |(y : ℝ)| / (k * B)}

/-- Measurable record proxy of shortMeasSet. -/
def recShortSet (vr B δ η : ℝ) (s t' : Time) (A : ℝ) : Set (Counts × Marks) :=
  ⋂ (y : ℤ), {r : Counts × Marks | |(y : ℝ)| ≤ A * B ^ 2 →
    (flow realStep r.1 r.2 s (fun x : ℤ => (η / B) * ((x : ℝ) - y)) t' y ≤
        ((t' : ℝ) - (s : ℝ)) * vr - δ * B ∧
     flow realStep r.1 r.2 s (fun x : ℤ => (η / B) * ((y : ℝ) - (x : ℝ))) t' y ≤
        ((t' : ℝ) - (s : ℝ)) * vr - δ * B)}

lemma measurableSet_recUpperSet (vr B Mp eps k : ℝ) (s t' : Time) :
    MeasurableSet (recUpperSet vr B Mp eps k s t') := by
  apply MeasurableSet.iInter
  intro y
  exact (measurableSet_le (measurable_flow_on_record _ _ _ _) measurable_const).inter
    (measurableSet_le (measurable_flow_on_record _ _ _ _) measurable_const)

lemma measurableSet_recShortSet (vr B δ η : ℝ) (s t' : Time) (A : ℝ) :
    MeasurableSet (recShortSet vr B δ η s t' A) := by
  apply MeasurableSet.iInter
  intro y
  apply test_imp
  · exact test_const _
  · exact (measurableSet_le (measurable_flow_on_record _ _ _ _) measurable_const).inter
      (measurableSet_le (measurable_flow_on_record _ _ _ _) measurable_const)

lemma upperMeasSet_shift_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B Mp eps k : ℝ) (a t : Time) :
    P.real (upperMeasSet N M vr B Mp eps k a (a + t)) =
      P.real (upperMeasSet N M vr B Mp eps k 0 t) := by
  have hae : upperMeasSet N M vr B Mp eps k a (a + t) =ᵐ[P]
      (preResume N M a) ⁻¹' recUpperSet vr B Mp eps k 0 t := by
    have hg : ∀ᵐ ω ∂P, good (N ω) := by
      filter_upwards [search_event (cell_inputs hM).1] with ω hω
      exact hω.1
    filter_upwards [hg] with ω hω
    have hfl0 : ∀ (h : Profile ℝ) (y : ℤ),
        flow realStep (resumeAt a (N ω, marks (M ω))).1
          (resumeAt a (N ω, marks (M ω))).2 0 h t y =
        flow realStep (N ω) (marks (M ω)) a h (a + t) y := by
      intro h y
      have hh := flow_resume_shift_eq (b := marks (M ω)) hω a 0 t
        (by simp : (0 : Time) ≤ t) h y
      simpa only [add_zero] using hh
    have hdur : ((a + t : Time) : ℝ) - (a : ℝ) = (t : ℝ) := by push_cast; ring
    have hzero : ((0 : Time) : ℝ) = (0 : ℝ) := rfl
    simp only [upperMeasSet, recUpperSet, preResume, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_preimage, hfl0, hdur, hzero, sub_zero]
  have h1 := shift_pre_real_eq hM a (measurableSet_recUpperSet vr B Mp eps k 0 t) hae
  have h2 : (fun ω : Ω => (N ω, marks (M ω))) ⁻¹' recUpperSet vr B Mp eps k 0 t =
      upperMeasSet N M vr B Mp eps k 0 t := by
    ext ω
    simp [upperMeasSet, recUpperSet]
  rwa [h2] at h1

lemma shortMeasSet_shift_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B δ η A : ℝ) (a t : Time) :
    P.real (shortMeasSet N M vr B δ η a (a + t) A) =
      P.real (shortMeasSet N M vr B δ η 0 t A) := by
  have hae : shortMeasSet N M vr B δ η a (a + t) A =ᵐ[P]
      (preResume N M a) ⁻¹' recShortSet vr B δ η 0 t A := by
    have hg : ∀ᵐ ω ∂P, good (N ω) := by
      filter_upwards [search_event (cell_inputs hM).1] with ω hω
      exact hω.1
    filter_upwards [hg] with ω hω
    have hfl0 : ∀ (h : Profile ℝ) (y : ℤ),
        flow realStep (resumeAt a (N ω, marks (M ω))).1
          (resumeAt a (N ω, marks (M ω))).2 0 h t y =
        flow realStep (N ω) (marks (M ω)) a h (a + t) y := by
      intro h y
      have hh := flow_resume_shift_eq (b := marks (M ω)) hω a 0 t
        (by simp : (0 : Time) ≤ t) h y
      simpa only [add_zero] using hh
    have hdur : ((a + t : Time) : ℝ) - (a : ℝ) = (t : ℝ) := by push_cast; ring
    have hzero : ((0 : Time) : ℝ) = (0 : ℝ) := rfl
    simp only [shortMeasSet, recShortSet, preResume, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_preimage, hfl0, hdur, hzero, sub_zero]
  have h1 := shift_pre_real_eq hM a (measurableSet_recShortSet vr B δ η 0 t A) hae
  have h2 : (fun ω : Ω => (N ω, marks (M ω))) ⁻¹' recShortSet vr B δ η 0 t A =
      shortMeasSet N M vr B δ η 0 t A := by
    ext ω
    simp [shortMeasSet, recShortSet]
  rwa [h2] at h1

lemma blockMeasSet_shift_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B δ η A Mp eps k : ℝ) (a t : Time) :
    P.real (blockMeasSet N M vr B δ η A Mp eps k a (a + t)) =
      P.real (blockMeasSet N M vr B δ η A Mp eps k 0 t) := by
  have hSae : shortMeasSet N M vr B δ η a (a + t) A =ᵐ[P]
      (preResume N M a) ⁻¹' recShortSet vr B δ η 0 t A := by
    have hg : ∀ᵐ ω ∂P, good (N ω) := by
      filter_upwards [search_event (cell_inputs hM).1] with ω hω
      exact hω.1
    filter_upwards [hg] with ω hω
    have hfl0 : ∀ (h : Profile ℝ) (y : ℤ),
        flow realStep (resumeAt a (N ω, marks (M ω))).1
          (resumeAt a (N ω, marks (M ω))).2 0 h t y =
        flow realStep (N ω) (marks (M ω)) a h (a + t) y := by
      intro h y
      have hh := flow_resume_shift_eq (b := marks (M ω)) hω a 0 t
        (by simp : (0 : Time) ≤ t) h y
      simpa only [add_zero] using hh
    have hdur : ((a + t : Time) : ℝ) - (a : ℝ) = (t : ℝ) := by push_cast; ring
    have hzero : ((0 : Time) : ℝ) = (0 : ℝ) := rfl
    simp only [shortMeasSet, recShortSet, preResume, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_preimage, hfl0, hdur, hzero, sub_zero]
  have hUae : upperMeasSet N M vr B Mp eps k a (a + t) =ᵐ[P]
      (preResume N M a) ⁻¹' recUpperSet vr B Mp eps k 0 t := by
    have hg : ∀ᵐ ω ∂P, good (N ω) := by
      filter_upwards [search_event (cell_inputs hM).1] with ω hω
      exact hω.1
    filter_upwards [hg] with ω hω
    have hfl0 : ∀ (h : Profile ℝ) (y : ℤ),
        flow realStep (resumeAt a (N ω, marks (M ω))).1
          (resumeAt a (N ω, marks (M ω))).2 0 h t y =
        flow realStep (N ω) (marks (M ω)) a h (a + t) y := by
      intro h y
      have hh := flow_resume_shift_eq (b := marks (M ω)) hω a 0 t
        (by simp : (0 : Time) ≤ t) h y
      simpa only [add_zero] using hh
    have hdur : ((a + t : Time) : ℝ) - (a : ℝ) = (t : ℝ) := by push_cast; ring
    have hzero : ((0 : Time) : ℝ) = (0 : ℝ) := rfl
    simp only [upperMeasSet, recUpperSet, preResume, Set.mem_iInter,
      Set.mem_ofPred_eq, Set.mem_preimage, hfl0, hdur, hzero, sub_zero]
  have hBoth : blockMeasSet N M vr B δ η A Mp eps k a (a + t) =ᵐ[P]
      (preResume N M a) ⁻¹'
        (recShortSet vr B δ η 0 t A ∩ recUpperSet vr B Mp eps k 0 t) := by
    filter_upwards [hSae, hUae] with ω h1 h2
    exact and_congr h1 h2
  have hmain := shift_pre_real_eq hM a
    ((measurableSet_recShortSet vr B δ η 0 t A).inter
      (measurableSet_recUpperSet vr B Mp eps k 0 t)) hBoth
  have hset : (fun ω : Ω => (N ω, marks (M ω))) ⁻¹'
      (recShortSet vr B δ η 0 t A ∩ recUpperSet vr B Mp eps k 0 t) =
      blockMeasSet N M vr B δ η A Mp eps k 0 t := by
    ext ω
    simp [blockMeasSet, shortMeasSet, upperMeasSet, recShortSet, recUpperSet]
  rwa [hset] at hmain

end PhysicalScaleRatio

end TetrominoDeposition.Cell
