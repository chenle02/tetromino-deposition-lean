/-
Le Chen. Time translation in law of shortfall intervals and independence of past and restarted
future via markedRestart. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioPenaltyAll
public import TetrominoDeposition.Cell.RestartClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

namespace PhysicalScaleRatio

/-- Restarted record is measurable on the original record. -/
lemma measurable_resumeAt (a : Time) : Measurable (resumeAt a) :=
  ((markedRestart.{0}).1 a).1

/-- The restarted (Counts, Marks) pair has the same law as the original pair. -/
lemma record_resume_id {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (a : Time) :
    IdentDistrib (fun ω : Ω => resumeAt a (N ω, marks (M ω)))
      (fun ω : Ω => (N ω, marks (M ω))) P P := by
  have hmr := (markedRestart.{u}).2 (cellLaw α) Ω P N (marks ∘ M) (cell_inputs hM) a
  exact hmr.2.comp measurable_fst

/-- Independence of past (stopped at a) and future (resumed at a) records. -/
lemma past_future_indep {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (a : Time) :
    IndepFun
      (fun ω : Ω => (stopped (N ω) (marks (M ω)) a, earlierScores a (scores (N ω) (marks (M ω)))))
      (fun ω : Ω => (resumeAt a (N ω, marks (M ω)), laterScores a (scores (N ω) (marks (M ω)))))
      P := by
  have hmr := (markedRestart.{u}).2 (cellLaw α) Ω P N (marks ∘ M) (cell_inputs hM) a
  exact hmr.1

/-- Route membership on a restarted window versus the shifted original window. -/
lemma weightsAt_resume_zero {n : Counts} {b : Marks} (hn : good n) (a : Time) (t : Time)
    (x y q : ℤ) :
    q ∈ weightsAt (resumeAt a (n, b)).1 (resumeAt a (n, b)).2 0 t x y ↔
      q ∈ weightsAt n b a (a + t) x y := by
  have hrr := ((markedRestart.{0}).1 a).2 n hn b
  constructor
  · rintro ⟨cs, hcs⟩
    refine ⟨cs, ?_⟩
    have h := (hrr.2 ⟨(0, t), by positivity⟩ y cs x q).mp hcs
    simpa only [add_zero] using h
  · rintro ⟨cs, hcs⟩
    refine ⟨cs, ?_⟩
    have h : Route n b (a + (0 : Time)) y (Ioc (a + (0 : Time)) (a + t)) cs x q := by
      simpa only [add_zero] using hcs
    exact (hrr.2 ⟨(0, t), by positivity⟩ y cs x q).mpr h

/-- Probability of the shortfall good condition on interval (a, a + t] equals
that on (0, t] (for the scale B of the duration t and speed v). -/
lemma shortfall_shift_prob_eq {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (a t : Time) {v B δ η A : ℝ}
    (hB : 0 < B) (hη : 0 < η) :
    P.real {ω : Ω | ∀ x y q : ℤ, |(y : ℝ)| ≤ A * B ^ 2 →
        q ∈ weightsAt (N ω) (marks (M ω)) a (a + t) x y →
        (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / B ≤ -δ * B} =
      P.real (shortfallGoodSet N M v B δ η t A) := by
  let S : Set (Counts × Marks) := measShortfallSet v B δ η t A
  have hSmeas : MeasurableSet S := measurableSet_measShortfallSet v B δ η t A
  have hg : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact hω.1
  have hae1 : {ω : Ω | ∀ x y q : ℤ, |(y : ℝ)| ≤ A * B ^ 2 →
        q ∈ weightsAt (N ω) (marks (M ω)) a (a + t) x y →
        (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / B ≤ -δ * B} =ᵐ[P]
      {ω : Ω | (resumeAt a (N ω, marks (M ω))) ∈ S} := by
    filter_upwards [hg] with ω hω
    let r := resumeAt a (N ω, marks (M ω))
    have hrgood : good r.1 :=
      ((markedRestart.{u}).1 a).2 (N ω) hω (marks (M ω)) |>.1
    have hmem := shortfall_mem_iff_meas (N := r.1) (b := r.2) (v := v) (t := t) (A := A) (δ := δ) hrgood hB hη
    have hiff : (∀ x y q : ℤ, |(y : ℝ)| ≤ A * B ^ 2 →
          q ∈ weightsAt (N ω) (marks (M ω)) a (a + t) x y →
          (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / B ≤ -δ * B) ↔
        (∀ x y q : ℤ, |(y : ℝ)| ≤ A * B ^ 2 →
          q ∈ weightsAt r.1 r.2 0 t x y →
          (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / B ≤ -δ * B) := by
      constructor
      · intro h x y q hy hq
        exact h x y q hy ((weightsAt_resume_zero hω a t x y q).mp hq)
      · intro h x y q hy hq
        exact h x y q hy ((weightsAt_resume_zero hω a t x y q).mpr hq)
    exact hiff.trans hmem
  have hP1 := congrArg ENNReal.toReal (measure_congr hae1)
  have hID := record_resume_id hM a
  have hmap := hID.measure_mem_eq hSmeas
  have hP2 := congrArg ENNReal.toReal hmap
  calc
    P.real {ω : Ω | ∀ x y q : ℤ, |(y : ℝ)| ≤ A * B ^ 2 →
        q ∈ weightsAt (N ω) (marks (M ω)) a (a + t) x y →
        (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / B ≤ -δ * B} =
        P.real {ω : Ω | (resumeAt a (N ω, marks (M ω))) ∈ S} := hP1
    _ = P.real {ω : Ω | (N ω, marks (M ω)) ∈ S} := hP2
    _ = P.real (shortfallGoodSet N M v B δ η t A) :=
      (shortfallGoodSet_real_eq hM hB hη).symm

/-- Lower probability bound for shortfall on the shifted interval (a, a + t]
from ScaleShortfallInput at duration t. -/
lemma shortfall_shift_prob_ge {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {v B : ℝ → ℝ}
    (hSS : ScaleShortfallInput.{u} α v B) (hB : ∀ t, 0 < t → 0 < B t)
    {N : Ω → Counts} {M : Ω → Bits} (hM : MarkedClocks α P N M) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      ∀ A : ℝ, 1 ≤ A → ∃ p t₁ : ℝ, 0 < p ∧ 1 ≤ t₁ ∧
        ∀ (t : Time), t₁ ≤ (t : ℝ) → ∀ (a : Time),
          p ≤ P.real {ω : Ω | ∀ x y q : ℤ, |(y : ℝ)| ≤ A * (B (t : ℝ)) ^ 2 →
            q ∈ weightsAt (N ω) (marks (M ω)) a (a + t) x y →
            (q : ℝ) - (t : ℝ) * (v 0) + η * |(x : ℝ) - y| / B (t : ℝ) ≤ -δ * B (t : ℝ)} := by
  obtain ⟨δ, η, hδ, hη, hA⟩ := hSS
  refine ⟨δ, η, hδ, hη, ?_⟩
  intro A hA1
  obtain ⟨p, t₁, hp, ht₁, hbound⟩ := hA A hA1
  refine ⟨p, t₁, hp, ht₁, ?_⟩
  intro t ht a
  have hBt : 0 < B (t : ℝ) := hB (t : ℝ) (lt_of_lt_of_le (by linarith : (0:ℝ) < t₁) ht)
  have h1 := hbound Ω P N M hM t ht
  rw [← shortfall_shift_prob_eq (v := v 0) (B := B (t : ℝ)) hM a t hBt hη] at h1
  exact h1

end PhysicalScaleRatio

end TetrominoDeposition.Cell
