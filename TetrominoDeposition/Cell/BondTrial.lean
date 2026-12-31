/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.TwoAges

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {u v : ℝ} {z : ℤ} {s t : Time} {w : Window} {k : ℕ}

def oneAttempt (N : Ω → Counts) (M : Ω → Marks) (t : Time) : Set Ω :=
  (resumeAt t ∘ recordOf N M) ⁻¹' trial 0 (cell true)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma attempt_meas (h : Inputs μ P N M) (t : Time) : MeasurableSet (oneAttempt N M t) :=
  (trial_meas _ _).preimage ((resume_meas t).comp (record_meas h))

lemma attempt_mass (h : Inputs (cellLaw α) P N M) (t : Time) :
    P.real (oneAttempt N M t) = Real.exp (-1) * (α : ℝ) := by
  have e : recordOf N M ⁻¹' trial 0 (cell true) =
      (atCut 1 ∘ recordOf N M) ⁻¹' trial 0 (cell true) :=
    Set.ext fun ω => (trial_stop _ _ _).symm
  rw [oneAttempt,fresh_mass h _ _ (trial_meas _ _),e,trial_mass h,trialProb,cellLaw,
    bernoulliMeasure_real_apply_singleton_left _ (by decide)]

lemma attempt_indep (h : Inputs μ P N M) (t : Time) :
    IndepFun ((oneAttempt N M t).indicator fun _ => (1:ℝ))
      (fun ω => bond (sampleScores N M ω) (initialWindow t) 0 0) P := by
  let F := (trial 0 (cell true)).indicator fun _ => (1:ℝ)
  have hf : Measurable F := measurable_const.indicator (trial_meas _ _)
  have hi := (split_records h t).1.symm.comp (hf.comp measurable_fst)
    ((bond_meas (initialWindow t) 0 0).comp measurable_snd)
  have e : (F ∘ Prod.fst) ∘ nextRecord t ∘ sampleRecord N M =
      ((oneAttempt N M t).indicator fun _ => (1:ℝ)) := by
    funext ω
    by_cases hω : ω ∈ oneAttempt N M t
    · exact (indicator_of_mem (show resumeAt t (N ω,M ω) ∈ trial 0 (cell true) from hω)
        (fun _ => (1:ℝ))).trans (indicator_of_mem hω (fun _ => (1:ℝ))).symm
    · exact (indicator_of_notMem (show resumeAt t (N ω,M ω) ∉ trial 0 (cell true) from hω)
        (fun _ => (1:ℝ))).trans (indicator_of_notMem hω _).symm
  rw [e] at hi
  simpa only [comp_def,pastRecord,sampleRecord,bond,past_score,sampleScores] using hi

lemma attempt_step {n : Counts} {m : Marks} (hn : good n)
    (ha : resumeAt t (n,m) ∈ trial 0 (cell true)) :
    0 ≤ passage n m t (t+1) 1 0 := by
  have hg := (resume_routes hn t m).1
  have hp := first_offer (x:=1) (y:=0) hg ha.1 ha.2 (by unfold offers; decide)
  apply (probe_shift_time hn m t 1 1 0).mp
  rw [probe_iff hg]
  obtain ⟨q,e,cs,hq⟩ := optimal_weight hg (show (0:Time) ≤ 1 from bot_le)
    (ne_bot_of_gt ((WithBot.bot_lt_coe (0:ℤ)).trans_le hp))
  rw [e,← WithBot.coe_zero,WithBot.coe_le_coe] at hp
  exact ⟨q,⟨cs,hq⟩,hp⟩

end TetrominoDeposition.Cell
