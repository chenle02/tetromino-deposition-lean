/-
Le Chen. Measurable flow proxies for route-reward bounds and P.real set helpers. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioTarget
public import TetrominoDeposition.Cell.PassageClosure
public import TetrominoDeposition.Cell.RealMaximum
public import TetrominoDeposition.Cell.Tilt
public import TetrominoDeposition.Cell.RealReader
public import TetrominoDeposition.Cell.RestartClosure
public import TetrominoDeposition.Cell.OneCellLaw
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

lemma measurable_flow_on_record (s t : Time) (h : Profile ℝ) (y : ℤ) :
    Measurable (fun r : Counts × Marks => flow realStep r.1 r.2 s h t y) := by
  obtain ⟨read, hmr, heq⟩ := real_flow_causal s t y
  have hm : Measurable (fun r : Counts × Marks => read (stopped r.1 r.2 t, h)) :=
    hmr.comp ((measurable_stopped t).prodMk measurable_const)
  have hfeq : (fun r : Counts × Marks => flow realStep r.1 r.2 s h t y) =
      fun r => read (stopped r.1 r.2 t, h) := by
    funext r
    exact heq r.1 r.2 h
  rw [hfeq]
  exact hm

lemma measurable_flow_on_space {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Counts} {B : Ω → Marks} (hn : Measurable N) (hb : Measurable B)
    (s t : Time) (h : Profile ℝ) (y : ℤ) :
    Measurable (fun ω => flow realStep (N ω) (B ω) s h t y) :=
  (measurable_flow_on_record s t h y).comp (hn.prodMk hb)

/-- Every realized route reward in weightsAt is bounded by the flow value at h. -/
lemma weights_le_flow {n : Counts} {b : Marks} {s t : Time} {y : ℤ}
    (hn : good n) (h : Profile ℝ) {x q : ℤ} (hq : q ∈ weightsAt n b s t x y) :
    h x + (q : ℝ) ≤ flow realStep n b s h t y := by
  obtain ⟨cs, hcs⟩ := hq
  exact (profile_max (b := b) (s := s) (t := t) (y := y) hn h).2
    ⟨(cs, x, q), hcs, rfl⟩

/-- Conversely, if the flow value is at most K then so is every route reward in weightsAt. -/
lemma flow_le_of_weights {n : Counts} {b : Marks} {s t : Time} {y : ℤ}
    (hn : good n) (h : Profile ℝ) {K : ℝ}
    (hK : ∀ x q : ℤ, q ∈ weightsAt n b s t x y → h x + (q : ℝ) ≤ K) :
    flow realStep n b s h t y ≤ K := by
  obtain ⟨p, hp, heq⟩ := (profile_max (b := b) (s := s) (t := t) (y := y) hn h).1
  have hq : p.2.2 ∈ weightsAt n b s t p.2.1 y := ⟨p.1, hp⟩
  have hle := hK p.2.1 p.2.2 hq
  have hop : offer h p = h p.2.1 + (p.2.2 : ℝ) := rfl
  rw [hop] at heq
  rw [← heq]
  exact hle

lemma q_add_abs_le_iff {u d q K : ℝ} (hu : 0 ≤ u) :
    q + u * |d| ≤ K ↔ u * d + q ≤ K ∧ u * (-d) + q ≤ K := by
  have h1 : u * d ≤ u * |d| := mul_le_mul_of_nonneg_left (le_abs_self d) hu
  have h2 : u * (-d) ≤ u * |d| := by
    simpa using mul_le_mul_of_nonneg_left (neg_le_abs d) hu
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1', h2'⟩
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]; linarith
    · rw [abs_of_nonpos hd]; linarith

/-- Pointwise equivalence on good records of the shortfall bound at fixed y with two flow bounds. -/
lemma shortfall_at_y_iff {n : Counts} {b : Marks} {t : Time} {v B δ η : ℝ}
    {y : ℤ} (hn : good n) (hB : 0 < B) (hη : 0 < η) :
    (∀ x q : ℤ, q ∈ weightsAt n b 0 t x y →
      (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / B ≤ -δ * B) ↔
    (flow realStep n b 0 (fun x : ℤ => (η / B) * ((x : ℝ) - y)) t y ≤ (t : ℝ) * v - δ * B ∧
     flow realStep n b 0 (fun x : ℤ => (η / B) * ((y : ℝ) - (x : ℝ))) t y ≤ (t : ℝ) * v - δ * B) := by
  have hu : 0 ≤ η / B := div_nonneg hη.le hB.le
  have hrel : ∀ (x q : ℤ), (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / B ≤ -δ * B ↔
      ((η / B) * |(x : ℝ) - (y : ℝ)| + (q : ℝ)) ≤ (t : ℝ) * v - δ * B := by
    intro x q
    have hr : η * |(x : ℝ) - y| / B = (η / B) * |(x : ℝ) - (y : ℝ)| := by ring
    rw [hr]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hlin1 : ∀ x q : ℤ, q ∈ weightsAt n b 0 t x y →
        (η / B) * ((x : ℝ) - y) + (q : ℝ) ≤ (t : ℝ) * v - δ * B := by
      intro x q hq
      have h1 := (hrel x q).mp (h x q hq)
      have h2 : (η / B) * ((x : ℝ) - y) ≤ (η / B) * |(x : ℝ) - (y : ℝ)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hu
      linarith
    have hlin2 : ∀ x q : ℤ, q ∈ weightsAt n b 0 t x y →
        (η / B) * ((y : ℝ) - (x : ℝ)) + (q : ℝ) ≤ (t : ℝ) * v - δ * B := by
      intro x q hq
      have h1 := (hrel x q).mp (h x q hq)
      have h2 : (η / B) * ((y : ℝ) - (x : ℝ)) ≤ (η / B) * |(x : ℝ) - (y : ℝ)| := by
        have h' := mul_le_mul_of_nonneg_left (neg_le_abs ((x : ℝ) - y)) hu
        have hr : -((x : ℝ) - y) = (y : ℝ) - (x : ℝ) := by ring
        rw [hr] at h'
        exact h'
      linarith
    exact ⟨flow_le_of_weights hn _ hlin1, flow_le_of_weights hn _ hlin2⟩
  · rintro ⟨hf1, hf2⟩ x q hq
    rw [hrel x q, add_comm]
    apply (q_add_abs_le_iff hu).mpr
    have e1 := weights_le_flow hn (fun x : ℤ => (η / B) * ((x : ℝ) - y)) hq
    have e2 := weights_le_flow hn (fun x : ℤ => (η / B) * ((y : ℝ) - (x : ℝ))) hq
    constructor
    · have h' : (η / B) * ((x : ℝ) - y) + (q : ℝ) ≤ (t : ℝ) * v - δ * B := e1.trans hf1
      linarith
    · have h' : (η / B) * ((y : ℝ) - (x : ℝ)) + (q : ℝ) ≤ (t : ℝ) * v - δ * B := e2.trans hf2
      have he : (η / B) * (-((x : ℝ) - (y : ℝ))) = (η / B) * ((y : ℝ) - (x : ℝ)) := by ring
      rw [he]
      exact h'

/-- Measurable proxy on a Counts × Marks record for the shortfall good set. -/
def measShortfallSet (v B δ η : ℝ) (t : Time) (A : ℝ) : Set (Counts × Marks) :=
  ⋂ (y : ℤ) (_ : |(y : ℝ)| ≤ A * B ^ 2),
    {r : Counts × Marks |
      flow realStep r.1 r.2 0 (fun x : ℤ => (η / B) * ((x : ℝ) - y)) t y ≤ (t : ℝ) * v - δ * B ∧
      flow realStep r.1 r.2 0 (fun x : ℤ => (η / B) * ((y : ℝ) - (x : ℝ))) t y ≤ (t : ℝ) * v - δ * B}

lemma measurableSet_measShortfallSet (v B δ η : ℝ) (t : Time) (A : ℝ) :
    MeasurableSet (measShortfallSet v B δ η t A) := by
  apply MeasurableSet.iInter
  intro y
  apply MeasurableSet.iInter
  intro _
  change MeasurableSet
    ({r : Counts × Marks | flow realStep r.1 r.2 0 (fun x : ℤ => (η / B) * ((x : ℝ) - y)) t y ≤ (t : ℝ) * v - δ * B} ∩
     {r : Counts × Marks | flow realStep r.1 r.2 0 (fun x : ℤ => (η / B) * ((y : ℝ) - (x : ℝ))) t y ≤ (t : ℝ) * v - δ * B})
  apply MeasurableSet.inter
  · exact measurableSet_le (measurable_flow_on_record _ _ _ _) measurable_const
  · exact measurableSet_le (measurable_flow_on_record _ _ _ _) measurable_const

lemma shortfall_mem_iff_meas {N : Counts} {b : Marks} {v B δ η : ℝ} {t : Time}
    {A : ℝ} (hn : good N) (hB : 0 < B) (hη : 0 < η) :
    (∀ x y q : ℤ, |(y : ℝ)| ≤ A * B ^ 2 →
        q ∈ weightsAt N b 0 t x y →
        (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / B ≤ -δ * B) ↔
      (N, b) ∈ measShortfallSet v B δ η t A := by
  simp only [measShortfallSet, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h y hy
    exact (shortfall_at_y_iff hn hB hη).mp (fun x q hq => h x y q hy hq)
  · intro h x y q hy hq
    exact (shortfall_at_y_iff hn hB hη).mpr (h y hy) x q hq

lemma measurableShortfallPreimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (hM : MarkedClocks α P N M) {v B δ η : ℝ}
    {t : Time} {A : ℝ} :
    MeasurableSet {ω : Ω | (N ω, marks (M ω)) ∈ measShortfallSet v B δ η t A} :=
  (measurableSet_measShortfallSet v B δ η t A).preimage
    (hM.1.1.prodMk (marks_meas.comp hM.2.1))

lemma shortfallGoodSet_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v B δ η : ℝ} {t : Time} {A : ℝ}
    (hB : 0 < B) (hη : 0 < η) :
    shortfallGoodSet N M v B δ η t A =ᵐ[P]
      {ω : Ω | (N ω, marks (M ω)) ∈ measShortfallSet v B δ η t A} := by
  have hg : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact hω.1
  filter_upwards [hg] with ω hω
  exact shortfall_mem_iff_meas (b := marks (M ω)) hω hB hη

lemma shortfallGoodSet_nullMeas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v B δ η : ℝ} {t : Time} {A : ℝ}
    (hB : 0 < B) (hη : 0 < η) :
    NullMeasurableSet (shortfallGoodSet N M v B δ η t A) P :=
  (measurableShortfallPreimage hM).nullMeasurableSet.congr
    (shortfallGoodSet_ae hM hB hη).symm

lemma shortfallGoodSet_real_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v B δ η : ℝ} {t : Time} {A : ℝ}
    (hB : 0 < B) (hη : 0 < η) :
    P.real (shortfallGoodSet N M v B δ η t A) =
      P.real {ω : Ω | (N ω, marks (M ω)) ∈ measShortfallSet v B δ η t A} :=
  congrArg ENNReal.toReal (measure_congr (shortfallGoodSet_ae hM hB hη))

/-- For a null-measurable event, a bound on the probability of its complement
gives the complementary lower bound on its own probability. -/
lemma measureReal_ge_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) {ε : ℝ}
    (hε : P.real sᶜ ≤ ε) : 1 - ε ≤ P.real s := by
  have hadd := measureReal_add_measureReal_compl₀ hs
  have hu : P.real (Set.univ : Set Ω) = 1 := by simp
  rw [hu] at hadd
  linarith

/-- Countable union bound in ENNReal converted back to a real bound B. -/
lemma measureReal_iUnion_le_of_ennreal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : ℕ → Set Ω) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑' n : ℕ, P (E n) ≤ ENNReal.ofReal B) :
    P.real (⋃ n : ℕ, E n) ≤ B := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hB (le_trans (measure_iUnion_le E) h)

end PhysicalScaleRatio

end TetrominoDeposition.Cell
