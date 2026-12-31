/-
Le Chen. Lower height bound at top T and suffix reward penalty bound to site 0 at horizon T,
with P.real bounds on their bad sets from FixedTailBounds. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioGroupTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

namespace PhysicalScaleRatio

def lowerHeightSet {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits) (v0 Bsc M_L : ℝ)
    (T : Time) : Set Ω :=
  {ω | -(M_L * Bsc) ≤ height (N ω) (M ω) T 0 0 - (T : ℝ) * v0}

lemma lowerHeightSet_measurable {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Counts} {M : Ω → Bits} {P : Measure Ω} {α : unitInterval}
    (hM : MarkedClocks α P N M) (v0 Bsc M_L : ℝ) (T : Time) :
    MeasurableSet (lowerHeightSet N M v0 Bsc M_L T) := by
  have hflow : Measurable (fun ω : Ω =>
      flow realStep (N ω) (marks (M ω)) 0 (fun _ => 0) T 0) :=
    measurable_flow_on_space hM.1.1 (marks_meas.comp hM.2.1) _ _ _ _
  have hsub : Measurable (fun ω : Ω => height (N ω) (M ω) T 0 0 - (T : ℝ) * v0) :=
    hflow.sub measurable_const
  exact measurableSet_le measurable_const hsub

lemma lowerHeightSet_prob_ge {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {v B : ℝ → ℝ}
    {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {t₀ C c : ℝ} {T : Time} {Bsc M_L z : ℝ}
    (ht : t₀ ≤ (T : ℝ)) (hz1 : 1 ≤ z) (_hBscpos : 0 < Bsc) (hBTpos : 0 < B (T : ℝ))
    (hflat : ∀ (t s : Time) (y : ℤ) (z : ℝ), t₀ ≤ (t : ℝ) → (s : ℝ) ≤ (t : ℝ) →
      1 ≤ z → flatRisk P N M (v 0) s y (z * B (t : ℝ)) (z * (B (t : ℝ)) ^ 2) ≤
        C * Real.exp (-(c * z)))
    (hzscale : z * B (T : ℝ) ≤ M_L * Bsc) :
    1 - C * Real.exp (-(c * z)) ≤ P.real (lowerHeightSet N M (v 0) Bsc M_L T) := by
  have hp := hflat T T 0 z ht le_rfl hz1
  unfold flatRisk at hp
  have hnonneg : (0 : ℝ) ≤ P.real
      {ω : Ω | missed Cut.start 0 (z * B (T : ℝ) ^ 2) (N ω) (M ω) T 0} := measureReal_nonneg
  have hbad : P.real {ω : Ω |
      z * B (T : ℝ) < |height (N ω) (M ω) T 0 0 - (T : ℝ) * (v 0)|} ≤
      C * Real.exp (-(c * z)) := by linarith
  have hmeas : MeasurableSet (lowerHeightSet N M (v 0) Bsc M_L T) :=
    lowerHeightSet_measurable (M := M) (N := N) (P := P) (α := α) hM _ _ _ _
  apply measureReal_ge_of_compl_le hmeas.nullMeasurableSet
  have hsubset : (lowerHeightSet N M (v 0) Bsc M_L T)ᶜ ⊆
      {ω : Ω | z * B (T : ℝ) < |height (N ω) (M ω) T 0 0 - (T : ℝ) * (v 0)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hnot : ¬ (-(M_L * Bsc) ≤ height (N ω) (M ω) T 0 0 - (T : ℝ) * (v 0)) := hω
    have hlt : height (N ω) (M ω) T 0 0 - (T : ℝ) * (v 0) < -(M_L * Bsc) := lt_of_not_ge hnot
    have hdiff : height (N ω) (M ω) T 0 0 - (T : ℝ) * (v 0) ≤ 0 := by
      have hz0 : 0 ≤ z * B (T : ℝ) := by positivity
      linarith
    have habs : |height (N ω) (M ω) T 0 0 - (T : ℝ) * (v 0)| =
        -(height (N ω) (M ω) T 0 0 - (T : ℝ) * (v 0)) := abs_of_nonpos hdiff
    rw [habs]
    linarith
  exact (measureReal_mono hsubset).trans hbad

/-- Suffix reward penalty predicate on record (n, b): all cuts r <= T, output site 0. -/
def suffixPenaltyBound (n : Counts) (b : Marks) (v0 Bsc M_s : ℝ) (T : Time) : Prop :=
  ∀ r : Time, r ≤ T → ∀ x q : ℤ, q ∈ weightsAt n b r T x 0 →
    (q : ℝ) - ((T : ℝ) - (r : ℝ)) * v0 ≤ M_s * Bsc - |(x : ℝ)| / (4 * Bsc)

def suffixPenaltyBad {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits) (v0 Bsc M_s : ℝ)
    (T : Time) : Set Ω :=
  {ω | ¬ suffixPenaltyBound (N ω) (marks (M ω)) v0 Bsc M_s T}

lemma suffixPenalty_of_not_bad {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits}
    {v0 Bsc M_s : ℝ} {T : Time} {ω : Ω}
    (hω : ω ∉ suffixPenaltyBad N M v0 Bsc M_s T) :
    suffixPenaltyBound (N ω) (marks (M ω)) v0 Bsc M_s T :=
  not_not.mp hω

lemma suffixPenaltyBad_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    {v0r Bsc : ℝ} {Bf : ℝ → ℝ} {t₀ C c : ℝ} {T : Time} {u_pen : ℝ}
    (hM : MarkedClocks α P N M) (hIP : IntervalPenalty P N M v0r Bf t₀ C c)
    (ht : t₀ ≤ (T : ℝ)) (hBTpos : 0 < Bf (T : ℝ))
    (hBscpos : 0 < Bsc) (hBTle : Bf (T : ℝ) ≤ 2 * Bsc)
    (hu : 1 ≤ u_pen) :
    P.real (suffixPenaltyBad N M v0r Bsc (2 * u_pen) T) ≤ C * Real.exp (-(c * u_pen)) := by
  have hBadInt : P.real (intervalEvent N M v0r Bf T 0 u_pen) ≤ C * Real.exp (-(c * u_pen)) :=
    hIP T ht 0 u_pen hu
  have hnull : P.real {ω : Ω | ¬ good (N ω)} = 0 := real_not_good_eq_zero hM
  have hsub : suffixPenaltyBad N M v0r Bsc (2 * u_pen) T ⊆
      intervalEvent N M v0r Bf T 0 u_pen ∪ {ω : Ω | ¬ good (N ω)} := by
    intro ω hω
    by_cases hg : good (N ω)
    · by_contra hnot
      have hno : ω ∉ intervalEvent N M v0r Bf T 0 u_pen := by
        intro hmem
        exact hnot (Or.inl hmem)
      have hgood : suffixPenaltyBound (N ω) (marks (M ω)) v0r Bsc (2 * u_pen) T := by
        intro r hr x q hq
        have hout := intervalEvent_outside_bound (z := (0 : ℝ)) hno hr
          (x := x) (y := (0 : ℤ)) (q := q)
          (by have hs := sq_nonneg (Bf (T : ℝ)); simpa using hs) hq
        have hpen1 : |(x : ℝ)| / (4 * Bsc) ≤ |(x : ℝ)| / (2 * Bf (T : ℝ)) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          have hden : 2 * Bf (T : ℝ) ≤ 4 * Bsc := by linarith
          exact mul_le_mul_of_nonneg_left hden (abs_nonneg (x : ℝ))
        have hscale : u_pen * Bf (T : ℝ) ≤ (2 * u_pen) * Bsc := by
          calc
            u_pen * Bf (T : ℝ) ≤ u_pen * (2 * Bsc) :=
              mul_le_mul_of_nonneg_left hBTle (by linarith)
            _ = (2 * u_pen) * Bsc := by ring
        simp only [Int.cast_zero, sub_zero] at hout
        linarith
      have hnotbad : ω ∉ suffixPenaltyBad N M v0r Bsc (2 * u_pen) T :=
        fun hbad => hbad hgood
      exact hnotbad hω
    · exact Or.inr hg
  have hU := measureReal_union_le (μ := P)
    (intervalEvent N M v0r Bf T 0 u_pen) {ω : Ω | ¬ good (N ω)}
  have hM1 := measureReal_mono (μ := P) hsub
  linarith

end PhysicalScaleRatio

end TetrominoDeposition.Cell
