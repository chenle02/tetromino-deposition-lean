/-
Le Chen. Independence and shift helpers for interval events built from flow values. Book,
Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioLength
public import TetrominoDeposition.Graphical.Stop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

namespace PhysicalScaleRatio

/-- Exact P.real product formula for independent events given by a.e.-equal
measurable preimages of f and g. -/
lemma measureReal_inter_eq_mul_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : Ω → α} {g : Ω → β} (hfg : IndepFun f g P)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {A B : Set Ω} (hA : A =ᵐ[P] f ⁻¹' s) (hB : B =ᵐ[P] g ⁻¹' t) :
    P.real (A ∩ B) = P.real A * P.real B := by
  have hinter : A ∩ B =ᵐ[P] f ⁻¹' s ∩ g ⁻¹' t := by
    filter_upwards [hA, hB] with ω h1 h2
    exact and_congr h1 h2
  have hmul : P (A ∩ B) = P (f ⁻¹' s) * P (g ⁻¹' t) := by
    rw [measure_congr hinter]
    exact hfg.measure_inter_preimage_eq_mul s t hs ht
  have hAeq : P A = P (f ⁻¹' s) := measure_congr hA
  have hBeq : P B = P (g ⁻¹' t) := measure_congr hB
  simp only [measureReal_def]
  rw [hmul, ENNReal.toReal_mul, hAeq, hBeq]

/-- Flow value on a shifted window equals flow on the restarted window (good records). -/
lemma flow_resume_shift_eq {n : Counts} {b : Marks} (hn : good n) (a s t : Time)
    (hst : s ≤ t) (h : Profile ℝ) (y : ℤ) :
    flow realStep (resumeAt a (n, b)).1 (resumeAt a (n, b)).2 s h t y =
      flow realStep n b (a + s) h (a + t) y := by
  have hrr := ((markedRestart.{0}).1 a).2 n hn b
  have hrgood : good (resumeAt a (n, b)).1 := hrr.1
  have hroutes : routes (resumeAt a (n, b)).1 (resumeAt a (n, b)).2 s t y =
      routes n b (a + s) (a + t) y := by
    apply Set.ext
    intro p
    have h := hrr.2 (⟨(s, t), hst⟩ : Window) y p.1 p.2.1 p.2.2
    exact h
  have h1 := profile_max (b := (resumeAt a (n, b)).2) (s := s) (t := t) (y := y) hrgood h
  have h2 := profile_max (b := b) (s := a + s) (t := a + t) (y := y) hn h
  rw [hroutes] at h1
  apply le_antisymm
  · exact h2.2 h1.1
  · exact h1.2 h2.1

/-- Flow inequality on shifted original window (a+s, a+t] is a.e. a measurable
preimage of the resumed record. -/
lemma flow_shift_ae_preimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (a s t : Time) (hst : s ≤ t) (h : Profile ℝ) (y : ℤ)
    {Sval : Set ℝ} :
    {ω : Ω | flow realStep (N ω) (marks (M ω)) (a + s) h (a + t) y ∈ Sval} =ᵐ[P]
      (fun ω : Ω => resumeAt a (N ω, marks (M ω))) ⁻¹'
        {r : Counts × Marks | flow realStep r.1 r.2 s h t y ∈ Sval} := by
  have hg : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact hω.1
  filter_upwards [hg] with ω hω
  have he := flow_resume_shift_eq (b := marks (M ω)) hω a s t hst h y
  show (flow realStep (N ω) (marks (M ω)) (a + s) h (a + t) y ∈ Sval) ↔
    (flow realStep (resumeAt a (N ω, marks (M ω))).1 (resumeAt a (N ω, marks (M ω))).2 s h t y ∈ Sval)
  rw [he]

/-- Extracting a truncation at t from a truncation at u (for t <= u) is a
measurable map on records. -/
def stopExtract (t : Time) (r : Counts × Marks) : Counts × Marks :=
  stopped r.1 r.2 t

lemma measurable_stopExtract (t : Time) : Measurable (stopExtract t) :=
  Graphical.measurable_stopped t

lemma stopped_eq_stopExtract {n : Counts} (hn : ∀ i, Monotone (n i)) (b : Marks)
    {t u : Time} (htu : t ≤ u) :
    stopExtract t (stopped n b u) = stopped n b t :=
  Graphical.stop_twice hn b htu

lemma measurable_N_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (hM : MarkedClocks α P N M) :
    ∀ᵐ ω ∂P, ∀ i, Monotone (N ω i) := by
  filter_upwards [hM.1.2.1] with ω hω i
  exact (hω i).2.1

/-- Chosen measurable reader for flow realStep at window (s, t') and site y. -/
def flowRead (s t' : Time) (y : ℤ) : (Counts × Marks) × Profile ℝ → ℝ :=
  (real_flow_causal s t' y).choose

lemma measurable_flowRead (s t' : Time) (y : ℤ) : Measurable (flowRead s t' y) :=
  (real_flow_causal s t' y).choose_spec.1

lemma flow_eq_flowRead (s t' : Time) (y : ℤ) (n : Counts) (b : Marks) (h : Profile ℝ) :
    flow realStep n b s h t' y = flowRead s t' y (stopped n b t', h) :=
  (real_flow_causal s t' y).choose_spec.2 n b h

/-- Flow inequality on a window ending t' <= u is a.e. a measurable preimage of
stopped counts/marks at u. -/
lemma flow_before_ae_stopped {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (s t' u : Time) (ht'u : t' ≤ u) (h : Profile ℝ) (y : ℤ)
    {Sval : Set ℝ} :
    {ω : Ω | flow realStep (N ω) (marks (M ω)) s h t' y ∈ Sval} =ᵐ[P]
      (fun ω : Ω => stopped (N ω) (marks (M ω)) u) ⁻¹'
        {r : Counts × Marks | flowRead s t' y (stopExtract t' r, h) ∈ Sval} := by
  have hmono := measurable_N_mono hM
  filter_upwards [hmono] with ω hωm
  have hstop : stopExtract t' (stopped (N ω) (marks (M ω)) u) = stopped (N ω) (marks (M ω)) t' :=
    stopped_eq_stopExtract hωm (marks (M ω)) ht'u
  have e1 := flow_eq_flowRead s t' y (N ω) (marks (M ω)) h
  show (flow realStep (N ω) (marks (M ω)) s h t' y ∈ Sval) ↔
    (flowRead s t' y (stopExtract t' (stopped (N ω) (marks (M ω)) u), h) ∈ Sval)
  rw [e1, hstop]

lemma measurableSet_beforePreimage (s t' : Time) (h : Profile ℝ) (y : ℤ) (Sval : Set ℝ)
    (hSval : MeasurableSet Sval) :
    MeasurableSet {r : Counts × Marks | flowRead s t' y (stopExtract t' r, h) ∈ Sval} := by
  apply hSval.preimage
  exact (measurable_flowRead s t' y).comp
    ((measurable_stopExtract t').prodMk measurable_const)

end PhysicalScaleRatio

end TetrominoDeposition.Cell
