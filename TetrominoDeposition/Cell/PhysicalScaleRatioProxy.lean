/-
Le Chen. Proxies of events under stopped and restarted record maps, and cut independence of
measurable functions of them. Used for disjoint interval products. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioIndep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

section Proxies

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval}
  {N : Ω → Counts} {M : Ω → Bits}

/-- Map taking the stopped (counts, marks) record at time u. -/
def preStopped (N : Ω → Counts) (M : Ω → Bits) (u : Time) (ω : Ω) : Counts × Marks :=
  stopped (N ω) (marks (M ω)) u

/-- Map taking the resumed (counts, marks) record at time u. -/
def preResume (N : Ω → Counts) (M : Ω → Bits) (u : Time) (ω : Ω) : Counts × Marks :=
  resumeAt u (N ω, marks (M ω))

lemma measurable_preStopped (hM : MarkedClocks α P N M) (u : Time) :
    Measurable (preStopped N M u) :=
  (Graphical.measurable_stopped u).comp (hM.1.1.prodMk (marks_meas.comp hM.2.1))

lemma measurable_preResume (hM : MarkedClocks α P N M) (u : Time) :
    Measurable (preResume N M u) :=
  (measurable_resumeAt u).comp (hM.1.1.prodMk (marks_meas.comp hM.2.1))

/-- E is a.e. the preimage under f of a measurable set of records. -/
def RecProx (P : Measure Ω) (f : Ω → Counts × Marks) (E : Set Ω) : Prop :=
  ∃ S : Set (Counts × Marks), MeasurableSet S ∧ E =ᵐ[P] f ⁻¹' S

lemma RecProx.inter {P : Measure Ω} {f : Ω → Counts × Marks} {E₁ E₂ : Set Ω}
    (h₁ : RecProx P f E₁) (h₂ : RecProx P f E₂) :
    RecProx P f (E₁ ∩ E₂) := by
  obtain ⟨S₁, hS₁, he₁⟩ := h₁
  obtain ⟨S₂, hS₂, he₂⟩ := h₂
  refine ⟨S₁ ∩ S₂, hS₁.inter hS₂, ?_⟩
  filter_upwards [he₁, he₂] with ω e₁ e₂
  exact and_congr e₁ e₂

/-- Cut independence: a stopped proxy before u and a resume proxy after u multiply. -/
lemma measureReal_inter_of_cut_prox [IsProbabilityMeasure P]
    (hM : MarkedClocks α P N M) (u : Time) {E₁ E₂ : Set Ω}
    (h₁ : RecProx P (preStopped N M u) E₁)
    (h₂ : RecProx P (preResume N M u) E₂) :
    P.real (E₁ ∩ E₂) = P.real E₁ * P.real E₂ := by
  have hInd : IndepFun (preStopped N M u) (preResume N M u) P := by
    have h0 := (past_future_indep hM u).comp (measurable_fst) (measurable_fst)
    exact h0
  obtain ⟨S₁, hS₁, he₁⟩ := h₁
  obtain ⟨S₂, hS₂, he₂⟩ := h₂
  exact measureReal_inter_eq_mul_of_ae hInd hS₁ hS₂ he₁ he₂

/-- A single flow condition on window (s, t') with t' <= u is a stopped proxy at u. -/
lemma flow_mem_stoppedProx [IsProbabilityMeasure P]
    (hM : MarkedClocks α P N M) (s t' u : Time) (ht'u : t' ≤ u) (h : Profile ℝ)
    (y : ℤ) (Sval : Set ℝ) (hSval : MeasurableSet Sval) :
    RecProx P (preStopped N M u)
      {ω : Ω | flow realStep (N ω) (marks (M ω)) s h t' y ∈ Sval} := by
  refine ⟨{r : Counts × Marks | flowRead s t' y (stopExtract t' r, h) ∈ Sval},
    measurableSet_beforePreimage s t' h y Sval hSval, ?_⟩
  exact flow_before_ae_stopped hM s t' u ht'u h y

/-- A single flow condition on window (u+s, u+t] is a resume proxy at u. -/
lemma flow_mem_resumeProx [IsProbabilityMeasure P]
    (hM : MarkedClocks α P N M) (u s t : Time) (hst : s ≤ t) (h : Profile ℝ)
    (y : ℤ) (Sval : Set ℝ) (hSval : MeasurableSet Sval) :
    RecProx P (preResume N M u)
      {ω : Ω | flow realStep (N ω) (marks (M ω)) (u + s) h (u + t) y ∈ Sval} := by
  refine ⟨{r : Counts × Marks | flow realStep r.1 r.2 s h t y ∈ Sval},
    hSval.preimage (measurable_flow_on_record s t h y), ?_⟩
  exact flow_shift_ae_preimage hM u s t hst h y

end Proxies

/-- Recursive grid of times starting at u with step t. -/
def gridTime (u t : Time) : ℕ → Time
  | 0 => u
  | (j + 1) => gridTime u t j + t

@[simp] lemma gridTime_zero (u t : Time) : gridTime u t 0 = u := rfl

@[simp] lemma gridTime_succ (u t : Time) (j : ℕ) :
    gridTime u t (j + 1) = gridTime u t j + t := rfl

lemma gridTime_add (u t : Time) (i j : ℕ) :
    gridTime u t (i + j) = gridTime u t i + gridTime 0 t j := by
  induction j with
  | zero => simp [gridTime]
  | succ j ih =>
    rw [Nat.add_succ, gridTime_succ, ih, gridTime_succ]
    exact add_assoc _ _ _

lemma gridTime_real (u t : Time) (j : ℕ) :
    (gridTime u t j : ℝ) = (u : ℝ) + (j : ℝ) * (t : ℝ) := by
  induction j with
  | zero => simp [gridTime]
  | succ j ih =>
    rw [gridTime_succ]
    push_cast
    rw [ih]
    ring

lemma gridTime_le {u t : Time} (ht : 0 ≤ (t : ℝ)) {i j : ℕ} (hij : i ≤ j) :
    gridTime u t i ≤ gridTime u t j := by
  have h1 := gridTime_real u t i
  have h2 := gridTime_real u t j
  have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hle : ((gridTime u t i : Time) : ℝ) ≤ ((gridTime u t j : Time) : ℝ) := by
    rw [h1, h2]
    nlinarith [mul_le_mul_of_nonneg_right hijR ht]
  exact_mod_cast hle

end PhysicalScaleRatio

end TetrominoDeposition.Cell
