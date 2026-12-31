/-
Le Chen. Prefix height bound at age h over all integer sites y with flow proxy and probability
lower bound from IntervalPenalty band sums. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioPenaltyBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

lemma intervalPenalty_bands_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Bits}
    {v0r : ℝ} {Bf : ℝ → ℝ} {t₀ C c : ℝ} {t : Time} {M' α : ℝ} {z : ℤ → ℝ}
    (hIP : IntervalPenalty P N M v0r Bf t₀ C c)
    (hC : 0 < C) (hc : 0 < c) (hα : 0 < α) (ht : t₀ ≤ (t : ℝ))
    (hM' : 1 + α ≤ M') :
    P.real (⋃ m : ℤ, intervalEvent N M v0r Bf t (z m)
      (M' + α * ((m.natAbs : ℝ) - 1))) ≤
      ((2 * C * Real.exp (c * α)) * (1 - Real.exp (-(c * α)))⁻¹) *
        Real.exp (-(c * M')) := by
  have hq0 : 0 ≤ Real.exp (-(c * α)) := (Real.exp_pos _).le
  have hca : 0 < c * α := mul_pos hc hα
  have hq1 : Real.exp (-(c * α)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hCexp : 0 ≤ C * (Real.exp (c * α) * Real.exp (-(c * M'))) :=
    mul_nonneg hC.le (by positivity)
  have hband : ∀ m : ℤ, P.real (intervalEvent N M v0r Bf t (z m)
        (M' + α * ((m.natAbs : ℝ) - 1))) ≤
      (C * (Real.exp (c * α) * Real.exp (-(c * M')))) *
        (Real.exp (-(c * α))) ^ m.natAbs := by
    intro m
    have hαn : 0 ≤ α * (m.natAbs : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg _)
    have hu : 1 ≤ M' + α * ((m.natAbs : ℝ) - 1) := by
      have hmul : α * ((m.natAbs : ℝ) - 1) = α * (m.natAbs : ℝ) - α := by ring
      rw [hmul]
      linarith
    have hpen := hIP t ht (z m) (M' + α * ((m.natAbs : ℝ) - 1)) hu
    rw [exp_linear_threshold_eq] at hpen
    simpa [mul_assoc] using hpen
  have hgeo := measureReal_bad_of_bands
    (D := C * (Real.exp (c * α) * Real.exp (-(c * M'))))
    hCexp hq0 hq1 (Bad := ⋃ m : ℤ, intervalEvent N M v0r Bf t (z m)
      (M' + α * ((m.natAbs : ℝ) - 1))) (band := fun m =>
        intervalEvent N M v0r Bf t (z m) (M' + α * ((m.natAbs : ℝ) - 1)))
    (Set.Subset.rfl) hband
  calc
    P.real (⋃ m : ℤ, intervalEvent N M v0r Bf t (z m)
        (M' + α * ((m.natAbs : ℝ) - 1)))
      ≤ (2 * (C * (Real.exp (c * α) * Real.exp (-(c * M'))))) *
        (1 - Real.exp (-(c * α)))⁻¹ := hgeo
    _ = ((2 * C * Real.exp (c * α)) * (1 - Real.exp (-(c * α)))⁻¹) *
        Real.exp (-(c * M')) := by ring

def prefixHeightFlowSet {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits)
    (vr Bsc Mp cp : ℝ) (h : Time) : Set Ω :=
  ⋂ (y : ℤ), {ω |
    flow realStep (N ω) (marks (M ω)) 0 (fun _ => 0) h y ≤
      (h : ℝ) * vr + Mp * Bsc + cp * |(y : ℝ)| / Bsc}

lemma prefixHeightFlowSet_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (vr Bsc Mp cp : ℝ) (h : Time) :
    MeasurableSet (prefixHeightFlowSet N M vr Bsc Mp cp h) := by
  apply MeasurableSet.iInter
  intro y
  exact measurableSet_le (measurable_flow_on_space hM.1.1 (marks_meas.comp hM.2.1) _ _ _ _)
    measurable_const

lemma prefixHeight_prob_ge_of_M0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    {v0r Bsc cp M0 τ : ℝ} {Bf : ℝ → ℝ} {t₀ C c : ℝ} {h : Time}
    (hM : MarkedClocks α P N M)
    (hIP : IntervalPenalty P N M v0r Bf t₀ C c)
    (hC : 0 < C) (hc : 0 < c) (ht : t₀ ≤ (h : ℝ))
    (hBscpos : 0 < Bsc) (hBh_lo : Bsc ≤ Bf (h : ℝ)) (hBh_hi : Bf (h : ℝ) ≤ 2 * Bsc)
    (hcp : 0 < cp) (hM0 : 1 + cp / 2 ≤ M0)
    (hbound : ((2 * C * Real.exp (c * (cp / 2))) *
        (1 - Real.exp (-(c * (cp / 2))))⁻¹) * Real.exp (-(c * M0)) ≤ τ) :
    1 - τ ≤ P.real (prefixHeightFlowSet N M v0r Bsc (2 * M0) cp h) := by
  have hαpos : 0 < cp / 2 := by linarith
  have hBhpos : 0 < Bf (h : ℝ) := lt_of_lt_of_le hBscpos hBh_lo
  let Bad : Set Ω := ⋃ m : ℤ, intervalEvent N M v0r Bf h ((m : ℝ) * Bsc ^ 2)
    (M0 + (cp / 2) * ((m.natAbs : ℝ) - 1))
  let G : Set Ω := prefixHeightFlowSet N M v0r Bsc (2 * M0) cp h
  have hGmeas : MeasurableSet G := prefixHeightFlowSet_measurable hM _ _ _ _ _
  have hBand := intervalPenalty_bands_at (z := fun m : ℤ => (m : ℝ) * Bsc ^ 2)
    (v0r := v0r) hIP hC hc hαpos ht hM0
  have hBadprob : P.real Bad ≤ τ := le_trans hBand hbound
  have hnull : P.real {ω : Ω | ¬ good (N ω)} = 0 := real_not_good_eq_zero hM
  apply measureReal_ge_of_bad_subset hGmeas hnull (Bad := Bad)
    (Null := {ω : Ω | ¬ good (N ω)}) _ hBadprob
  intro ω hω
  have hwnot : ω ∉ G := hω
  by_cases hg : good (N ω)
  · left
    by_contra hnotBad
    apply hwnot
    apply Set.mem_iInter.mpr
    intro y
    have hno : ∀ m : ℤ, ω ∉ intervalEvent N M v0r Bf h ((m : ℝ) * Bsc ^ 2)
        (M0 + (cp / 2) * ((m.natAbs : ℝ) - 1)) := by
      intro m hm
      exact hnotBad (Set.mem_iUnion.mpr ⟨m, hm⟩)
    have hRle : Bsc ^ 2 ≤ Bf (h : ℝ) ^ 2 := by nlinarith
    obtain ⟨m, hym⟩ := band_exists_cover (R := Bsc ^ 2) (by positivity : 0 < Bsc ^ 2) y
    have hym' : |(y : ℝ) - (m : ℝ) * Bsc ^ 2| ≤ Bf (h : ℝ) ^ 2 := le_trans hym hRle
    have hfl : flow realStep (N ω) (marks (M ω)) 0 (fun _ => 0) h y ≤
        (h : ℝ) * v0r + (2 * M0) * Bsc + cp * |(y : ℝ)| / Bsc := by
      apply flow_le_of_weights hg (fun _ => 0)
      intro x q hq
      have hout := intervalEvent_outside_bound (z := (m : ℝ) * Bsc ^ 2) (hno m)
        (by simp : (0 : Time) ≤ h) (x := x) (y := y) (q := q) hym' hq
      have hL := band_L_le_abs_y (R := Bsc ^ 2) (by positivity : 0 < Bsc ^ 2) hym
      have hpen_drop : (0 : ℝ) ≤ |(x : ℝ) - (y : ℝ)| / (2 * Bf (h : ℝ)) := by positivity
      have hαm : (cp / 2) * ((m.natAbs : ℝ) - 1) = (cp / 2) * (m.natAbs : ℝ) - cp / 2 := by ring
      have hu_n0 : 0 ≤ M0 + (cp / 2) * ((m.natAbs : ℝ) - 1) := by
        rw [hαm]
        have hαn : 0 ≤ (cp / 2) * (m.natAbs : ℝ) := mul_nonneg hαpos.le (Nat.cast_nonneg _)
        linarith
      have hstep1 : (M0 + (cp / 2) * ((m.natAbs : ℝ) - 1)) * Bf (h : ℝ) ≤
          (M0 + (cp / 2) * ((m.natAbs : ℝ) - 1)) * (2 * Bsc) :=
        mul_le_mul_of_nonneg_left hBh_hi hu_n0
      have hstep2 : (M0 + (cp / 2) * ((m.natAbs : ℝ) - 1)) * (2 * Bsc) =
          (2 * M0) * Bsc + (cp / Bsc) * (((m.natAbs : ℝ) - 1) * Bsc ^ 2) := by
        field_simp [ne_of_gt hBscpos]
      have hstep3 : (cp / Bsc) * (((m.natAbs : ℝ) - 1) * Bsc ^ 2) ≤
          (cp / Bsc) * |(y : ℝ)| :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      have hform : (cp / Bsc) * |(y : ℝ)| = cp * |(y : ℝ)| / Bsc := by
        simp only [div_eq_mul_inv]
        ring
      have hzero : ((0 : Time) : ℝ) = (0 : ℝ) := rfl
      rw [hzero, sub_zero] at hout
      rw [hstep2] at hstep1
      rw [hform] at hstep3
      simp only [zero_add]
      linarith
    exact hfl
  · exact Or.inr hg

end PhysicalScaleRatio

end TetrominoDeposition.Cell
