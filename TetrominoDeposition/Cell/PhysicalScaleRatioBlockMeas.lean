/-
Le Chen. Measurable block event (shortfall and upper path) on window (s, t'), with RecProx
certificates for disjoint-interval probability products. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioAssoc

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

lemma RecProx.iInter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Counts × Marks} {ι : Type*} [Countable ι] {E : ι → Set Ω}
    (h : ∀ i, RecProx P f (E i)) :
    RecProx P f (⋂ i : ι, E i) := by
  choose S hS hae using h
  refine ⟨⋂ i : ι, S i, MeasurableSet.iInter hS, ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ i, (ω ∈ E i ↔ ω ∈ f ⁻¹' S i) := ae_all_iff.mpr hae
  filter_upwards [hall] with ω hω
  constructor
  · intro h1
    simp only [Set.mem_preimage, Set.mem_iInter] at h1 ⊢
    exact fun i => (hω i).mp (h1 i)
  · intro h2
    simp only [Set.mem_preimage, Set.mem_iInter] at h2 ⊢
    exact fun i => (hω i).mpr (h2 i)

lemma RecProx.imp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Counts × Marks} {q : Ω → Prop} (hE : RecProx P f {ω : Ω | q ω}) (p : Prop) :
    RecProx P f {ω : Ω | p → q ω} := by
  by_cases hp : p
  · have hEq : {ω : Ω | p → q ω} = {ω : Ω | q ω} := by ext ω; simp [hp]
    rw [hEq]
    exact hE
  · have hEq : {ω : Ω | p → q ω} = (Set.univ : Set Ω) := by ext ω; simp [hp]
    rw [hEq]
    exact ⟨Set.univ, MeasurableSet.univ, by filter_upwards with ω; simp⟩

/-- Window (s, t') shortfall bound with duration (t' - s). -/
def shortfallWinBound (n : Counts) (b : Marks) (vr B δ η : ℝ) (s t' : Time)
    (A : ℝ) : Prop :=
  ∀ x y q : ℤ, |(y : ℝ)| ≤ A * B ^ 2 →
    q ∈ weightsAt n b s t' x y →
    (q : ℝ) - ((t' : ℝ) - (s : ℝ)) * vr + η * |(x : ℝ) - y| / B ≤ -δ * B

/-- Measurable shortfall flow-proxy set on Ω. -/
def shortMeasSet {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits)
    (vr B δ η : ℝ) (s t' : Time) (A : ℝ) : Set Ω :=
  ⋂ (y : ℤ), {ω : Ω | |(y : ℝ)| ≤ A * B ^ 2 →
    (flow realStep (N ω) (marks (M ω)) s (fun x : ℤ => (η / B) * ((x : ℝ) - y)) t' y ≤
        ((t' : ℝ) - (s : ℝ)) * vr - δ * B ∧
     flow realStep (N ω) (marks (M ω)) s (fun x : ℤ => (η / B) * ((y : ℝ) - (x : ℝ))) t' y ≤
        ((t' : ℝ) - (s : ℝ)) * vr - δ * B)}

/-- Measurable upper flow-proxy set on Ω. -/
def upperMeasSet {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits)
    (vr B Mp eps k : ℝ) (s t' : Time) : Set Ω :=
  ⋂ (y : ℤ), {ω : Ω |
    flow realStep (N ω) (marks (M ω)) s (fun x : ℤ => (1 / (2 * B)) * ((x : ℝ) - y)) t' y ≤
        ((t' : ℝ) - (s : ℝ)) * vr + Mp * B + eps * |(y : ℝ)| / (k * B) ∧
    flow realStep (N ω) (marks (M ω)) s (fun x : ℤ => (1 / (2 * B)) * ((y : ℝ) - (x : ℝ))) t' y ≤
        ((t' : ℝ) - (s : ℝ)) * vr + Mp * B + eps * |(y : ℝ)| / (k * B)}

def blockMeasSet {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits)
    (vr B δ η A Mp eps k : ℝ) (s t' : Time) : Set Ω :=
  shortMeasSet N M vr B δ η s t' A ∩ upperMeasSet N M vr B Mp eps k s t'

lemma shortMeasSet_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B δ η : ℝ) (s t' : Time) (A : ℝ) :
    MeasurableSet (shortMeasSet N M vr B δ η s t' A) := by
  apply MeasurableSet.iInter
  intro y
  apply test_imp
  · exact test_const _
  · exact (measurableSet_le (measurable_flow_on_space hM.1.1 (marks_meas.comp hM.2.1) _ _ _ _)
      measurable_const).inter
      (measurableSet_le (measurable_flow_on_space hM.1.1 (marks_meas.comp hM.2.1) _ _ _ _)
        measurable_const)

lemma upperMeasSet_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B Mp eps k : ℝ) (s t' : Time) :
    MeasurableSet (upperMeasSet N M vr B Mp eps k s t') := by
  apply MeasurableSet.iInter
  intro y
  exact (measurableSet_le (measurable_flow_on_space hM.1.1 (marks_meas.comp hM.2.1) _ _ _ _)
    measurable_const).inter
    (measurableSet_le (measurable_flow_on_space hM.1.1 (marks_meas.comp hM.2.1) _ _ _ _)
      measurable_const)

lemma blockMeasSet_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B δ η A Mp eps k : ℝ) (s t' : Time) :
    MeasurableSet (blockMeasSet N M vr B δ η A Mp eps k s t') :=
  (shortMeasSet_measurable hM vr B δ η s t' A).inter
    (upperMeasSet_measurable hM vr B Mp eps k s t')

lemma shortfallWin_mem_flow {n : Counts} {b : Marks} {vr B δ η A : ℝ} {s t' : Time}
    (hn : good n) (hB : 0 < B) (hη : 0 < η) :
    shortfallWinBound n b vr B δ η s t' A ↔
      ∀ (y : ℤ), |(y : ℝ)| ≤ A * B ^ 2 →
        (flow realStep n b s (fun x : ℤ => (η / B) * ((x : ℝ) - y)) t' y ≤
            ((t' : ℝ) - (s : ℝ)) * vr - δ * B ∧
         flow realStep n b s (fun x : ℤ => (η / B) * ((y : ℝ) - (x : ℝ))) t' y ≤
            ((t' : ℝ) - (s : ℝ)) * vr - δ * B) := by
  have hu : 0 ≤ η / B := div_nonneg hη.le hB.le
  have halg : ∀ (y x q : ℤ), ((q : ℝ) - ((t' : ℝ) - (s : ℝ)) * vr +
      η * |(x : ℝ) - y| / B ≤ -δ * B) ↔
      ((η / B) * |(x : ℝ) - (y : ℝ)| + (q : ℝ) ≤
        ((t' : ℝ) - (s : ℝ)) * vr - δ * B) := by
    intro y x q
    have hr : η * |(x : ℝ) - y| / B = (η / B) * |(x : ℝ) - y| := by ring
    rw [hr]
    constructor <;> intro h <;> linarith
  simp only [shortfallWinBound]
  constructor
  · intro h y hy
    apply (abs_linear_flow_iff (u := η / B)
      (K := ((t' : ℝ) - (s : ℝ)) * vr - δ * B) hn hu).mp
    intro x q hq
    exact (halg y x q).mp (h x y q hy hq)
  · intro h x y q hy hq
    have hy' := (abs_linear_flow_iff (u := η / B) hn hu).mpr (h y hy) x q hq
    exact (halg y x q).mpr hy'

lemma shortMeasSet_mem_iff {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits}
    {vr B δ η A : ℝ} {s t' : Time} {ω : Ω} (hn : good (N ω))
    (hB : 0 < B) (hη : 0 < η) :
    ω ∈ shortMeasSet N M vr B δ η s t' A ↔
      shortfallWinBound (N ω) (marks (M ω)) vr B δ η s t' A := by
  simp only [shortMeasSet, Set.mem_iInter, Set.mem_ofPred_eq]
  exact (shortfallWin_mem_flow hn hB hη).symm

lemma upperMeasSet_mem_iff {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits}
    {vr B Mp eps k : ℝ} {s t' : Time} {ω : Ω} (hn : good (N ω)) (hB : 0 < B) :
    ω ∈ upperMeasSet N M vr B Mp eps k s t' ↔
      upperPathBound (N ω) (marks (M ω)) vr B Mp eps k s t' := by
  simpa only [upperMeasSet, measUpperPathSet, Set.mem_iInter, Set.mem_ofPred_eq] using
    (upperPath_mem_iff_meas (n := N ω) (b := marks (M ω)) (v0 := vr) (Bs := B)
      (Mp := Mp) (eps := eps) (k := k) (s := s) (t' := t') hn hB).symm

lemma blockMeasSet_mem_iff {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits}
    {vr B δ η A Mp eps k : ℝ} {s t' : Time} {ω : Ω} (hn : good (N ω))
    (hB : 0 < B) (hη : 0 < η) :
    ω ∈ blockMeasSet N M vr B δ η A Mp eps k s t' ↔
      (shortfallWinBound (N ω) (marks (M ω)) vr B δ η s t' A ∧
       upperPathBound (N ω) (marks (M ω)) vr B Mp eps k s t') := by
  exact and_congr (shortMeasSet_mem_iff hn hB hη) (upperMeasSet_mem_iff hn hB)

lemma shortMeasSet_stoppedProx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B δ η A : ℝ) (s t' u : Time) (ht'u : t' ≤ u) :
    RecProx P (preStopped N M u) (shortMeasSet N M vr B δ η s t' A) := by
  rw [shortMeasSet]
  apply RecProx.iInter
  intro y
  exact RecProx.imp (p := |(y : ℝ)| ≤ A * B ^ 2)
    ((flow_mem_stoppedProx hM s t' u ht'u
        (fun x : ℤ => (η / B) * ((x : ℝ) - y)) y _ measurableSet_Iic).inter
      (flow_mem_stoppedProx hM s t' u ht'u
        (fun x : ℤ => (η / B) * ((y : ℝ) - (x : ℝ))) y _ measurableSet_Iic))

lemma upperMeasSet_stoppedProx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B Mp eps k : ℝ) (s t' u : Time) (ht'u : t' ≤ u) :
    RecProx P (preStopped N M u) (upperMeasSet N M vr B Mp eps k s t') := by
  rw [upperMeasSet]
  apply RecProx.iInter
  intro y
  exact (flow_mem_stoppedProx hM s t' u ht'u
      (fun x : ℤ => (1 / (2 * B)) * ((x : ℝ) - y)) y _ measurableSet_Iic).inter
    (flow_mem_stoppedProx hM s t' u ht'u
      (fun x : ℤ => (1 / (2 * B)) * ((y : ℝ) - (x : ℝ))) y _ measurableSet_Iic)

lemma blockMeasSet_stoppedProx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B δ η A Mp eps k : ℝ) (s t' u : Time) (ht'u : t' ≤ u) :
    RecProx P (preStopped N M u) (blockMeasSet N M vr B δ η A Mp eps k s t') :=
  (shortMeasSet_stoppedProx hM vr B δ η A s t' u ht'u).inter
    (upperMeasSet_stoppedProx hM vr B Mp eps k s t' u ht'u)

lemma shortMeasSet_resumeProx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B δ η A : ℝ) (c s₀ t₀ : Time) (hst : s₀ ≤ t₀) :
    RecProx P (preResume N M c) (shortMeasSet N M vr B δ η (c + s₀) (c + t₀) A) := by
  rw [shortMeasSet]
  apply RecProx.iInter
  intro y
  exact RecProx.imp (p := |(y : ℝ)| ≤ A * B ^ 2)
    ((flow_mem_resumeProx hM c s₀ t₀ hst
        (fun x : ℤ => (η / B) * ((x : ℝ) - y)) y _ measurableSet_Iic).inter
      (flow_mem_resumeProx hM c s₀ t₀ hst
        (fun x : ℤ => (η / B) * ((y : ℝ) - (x : ℝ))) y _ measurableSet_Iic))

lemma upperMeasSet_resumeProx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B Mp eps k : ℝ) (c s₀ t₀ : Time) (hst : s₀ ≤ t₀) :
    RecProx P (preResume N M c) (upperMeasSet N M vr B Mp eps k (c + s₀) (c + t₀)) := by
  rw [upperMeasSet]
  apply RecProx.iInter
  intro y
  exact (flow_mem_resumeProx hM c s₀ t₀ hst
      (fun x : ℤ => (1 / (2 * B)) * ((x : ℝ) - y)) y _ measurableSet_Iic).inter
    (flow_mem_resumeProx hM c s₀ t₀ hst
      (fun x : ℤ => (1 / (2 * B)) * ((y : ℝ) - (x : ℝ))) y _ measurableSet_Iic)

lemma blockMeasSet_resumeProx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr B δ η A Mp eps k : ℝ) (c s₀ t₀ : Time) (hst : s₀ ≤ t₀) :
    RecProx P (preResume N M c) (blockMeasSet N M vr B δ η A Mp eps k (c + s₀) (c + t₀)) :=
  (shortMeasSet_resumeProx hM vr B δ η A c s₀ t₀ hst).inter
    (upperMeasSet_resumeProx hM vr B Mp eps k c s₀ t₀ hst)

end PhysicalScaleRatio

end TetrominoDeposition.Cell
