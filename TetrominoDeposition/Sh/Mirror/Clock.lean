/-
T:sh-order, P:sh-chord (Chapter 20), K3. K3b. Joint clock law on the full time index, Chapter 4.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target
public import TetrominoDeposition.Sh.Mirror.History

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {B : Ω → Marks} {M : S → Counts} {D : S → Marks}
  {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma history_law (h : Inputs μ P N B) (h' : Inputs (μ.map mark) Q M D) (s : Finset Time) :
    P.map (traceAt id s ∘ recordOf N B) = Q.map (traceAt flipTag s ∘ recordOf M D) := by
  induction s using Finset.induction_on_max with
  | empty =>
    have he (j : Label → Label) : traceAt j ∅ = fun _ _ => 0 := by
      funext r t
      simp [traceAt]
    rw [he, he]
    simp [Function.comp_def]
  | insert t s ht ih =>
    rw [trace_step h _ _ _ ht, trace_step h' _ _ _ ht, ih, (snapshot_law h h' _).map_eq]

def path (j : Label → Label) (r : Catalogue) (t : Time) := view j t r

lemma path_meas (j : Label → Label) : Measurable (path j) :=
  Measurable.of_eval fun _ => view_meas _ _

lemma restrict_eq (s : Finset Time) (j : Label → Label) (r : Catalogue) :
    s.restrict (traceAt j s r) = s.restrict (path j r) := by
  funext t
  exact ite_eq_left t.property

lemma path_law (h : Inputs μ P N B) (h' : Inputs (μ.map mark) Q M D) :
    IdentDistrib (path id ∘ recordOf N B) (path flipTag ∘ recordOf M D) P Q := by
  have m := (path_meas id).comp (record_meas h)
  have m' := (path_meas flipTag).comp (record_meas h')
  refine ⟨m.aemeasurable, m'.aemeasurable, ?_⟩
  apply (isProjectiveLimit_map (X := fun t ω => path id (recordOf N B ω) t)
    (P := P) m.aemeasurable).unique
  intro s
  have he := congrArg (Measure.map s.restrict) (history_law h h' s)
  rw [Measure.map_map (Finset.measurable_restrict _) ((trace_meas _ _).comp (record_meas h)),
    Measure.map_map (Finset.measurable_restrict _) ((trace_meas _ _).comp (record_meas h'))] at he
  simp only [Function.comp_def, restrict_eq] at he
  rw [Measure.map_map (Finset.measurable_restrict _) m']
  exact he.symm

/-- Reflection permutes the independent labels, including the left-anchor
correction for each width. Deterministic cuts retain their whole past. -/
theorem clockReflection.{w} : ClockReflection.{w} := by
  refine ⟨catalogue, fun ν _ => ⟨clock_eq ν, ?_⟩⟩
  intro Ω₁ _ P₁ _ N₁ B₁ h₁ Ω₂ _ P₂ _ N₂ B₂ h₂
  let read (f : Time → Snapshot) (a : ℤ) (g : Mark) (t : Time) := f t (a,g)
  have mr : Measurable read := by
    unfold read
    exact Measurable.of_eval fun a => Measurable.of_eval fun g =>
      Measurable.of_eval fun t => (measurable_pi_apply (a,g)).comp (measurable_pi_apply t)
  exact (path_law h₁ h₂).comp mr

end TetrominoDeposition.Sh.Mirror
