/-
Le Chen. Probability bounds from FixedTailBounds (flatRisk and IntervalPenalty): lower height
bounds at fixed age/site and geometric band unions of intervalEvent. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioPenaltyOne

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

namespace PhysicalScaleRatio

/-- Outer-measure helper: if a measurable good set G misses only points of Bad
or of a null set Null, a P.real upper bound on Bad gives a lower bound on G. -/
lemma measureReal_ge_of_bad_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G Bad Null : Set Ω}
    (hG : MeasurableSet G) (hnull : P.real Null = 0)
    (hsub : Gᶜ ⊆ Bad ∪ Null) {ε : ℝ} (hbad : P.real Bad ≤ ε) :
    1 - ε ≤ P.real G := by
  have hu : P.real (Bad ∪ Null) ≤ ε := by
    have h1 := measureReal_union_le (μ := P) Bad Null
    linarith
  have h2 : P.real Gᶜ ≤ ε := (measureReal_mono hsub).trans hu
  exact measureReal_ge_of_compl_le hG.nullMeasurableSet h2

lemma real_not_good_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) : P.real {ω : Ω | ¬ good (N ω)} = 0 := by
  have hg : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact hω.1
  have hm : P {ω : Ω | ¬ good (N ω)} = 0 := by
    have he : {ω : Ω | ¬ good (N ω)} = {x : Ω | good (N x)}ᶜ := by ext ω; simp
    rw [he]
    exact mem_ae_iff.mp hg
  rw [measureReal_def, hm, ENNReal.toReal_zero]

/-- From the flatRisk conjunct of FixedTailBounds: two-sided absolute height
deviation at inner age s <= t and any site y bounded by z * B(t) with high prob. -/
lemma flatHeight_dev_le_prob {α : unitInterval} {v B : ℝ → ℝ}
    (hFB : FixedTailBounds.{u} α v B) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) :
    ∃ t₀ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (t s : Time) (y : ℤ) (z : ℝ), t₀ ≤ (t : ℝ) → (s : ℝ) ≤ (t : ℝ) →
        1 ≤ z →
        1 - C * Real.exp (-(c * z)) ≤
          P.real {ω | |height (N ω) (M ω) s y 0 - (s : ℝ) * (v 0)| ≤ z * B (t : ℝ)} := by
  obtain ⟨hDir, t₀, C, c, hC, hc, hall⟩ := hFB
  refine ⟨t₀, C, c, hC, hc, ?_⟩
  intro t s y z ht hst hz
  have hp := (hall Ω P N M hM).2.1 t ht s (by exact_mod_cast hst : s ≤ t) y z hz
  unfold flatRisk at hp
  have hnonneg : 0 ≤ P.real {ω : Ω | missed Cut.start y (z * B (t : ℝ) ^ 2) (N ω) (M ω) s 0} :=
    measureReal_nonneg
  have hbad : P.real {ω : Ω | z * B (t : ℝ) < |height (N ω) (M ω) s y 0 - (s : ℝ) * (v 0)|} ≤
      C * Real.exp (-(c * z)) := by linarith
  have hflow : Measurable (fun ω : Ω =>
      flow realStep (N ω) (marks (M ω)) 0 (fun _ => 0) s y) :=
    measurable_flow_on_space hM.1.1 (marks_meas.comp hM.2.1) _ _ _ _
  have hsub : Measurable (fun ω : Ω =>
      height (N ω) (M ω) s y 0 - (s : ℝ) * (v 0)) := hflow.sub measurable_const
  have hset : {ω : Ω | |height (N ω) (M ω) s y 0 - (s : ℝ) * (v 0)| ≤ z * B (t : ℝ)} =
      {ω : Ω | -(z * B (t : ℝ)) ≤ height (N ω) (M ω) s y 0 - (s : ℝ) * (v 0)} ∩
      {ω : Ω | height (N ω) (M ω) s y 0 - (s : ℝ) * (v 0) ≤ z * B (t : ℝ)} := by
    ext ω
    simp [abs_le]
  have hmeas : MeasurableSet {ω : Ω |
      |height (N ω) (M ω) s y 0 - (s : ℝ) * (v 0)| ≤ z * B (t : ℝ)} := by
    rw [hset]
    exact (measurableSet_le measurable_const hsub).inter (measurableSet_le hsub measurable_const)
  apply measureReal_ge_of_compl_le hmeas.nullMeasurableSet
  have hsubset : ({ω : Ω | |height (N ω) (M ω) s y 0 - (s : ℝ) * (v 0)| ≤ z * B (t : ℝ)})ᶜ ⊆
      {ω : Ω | z * B (t : ℝ) < |height (N ω) (M ω) s y 0 - (s : ℝ) * (v 0)|} := by
    intro ω hω
    exact lt_of_not_ge (by simpa using hω)
  exact (measureReal_mono hsubset).trans hbad

/-- Band union bound from IntervalPenalty alone at fixed horizon t, centres
m * B(t)^2 and thresholds M' + α(n-1) linear in n = natAbs m. -/
lemma intervalPenalty_band_union_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Bits}
    {v B : ℝ → ℝ} {t₀ C c : ℝ} {t : Time} {M' α : ℝ}
    (hIP : IntervalPenalty P N M (v 0) B t₀ C c)
    (hC : 0 < C) (hc : 0 < c) (hα : 0 < α) (ht : t₀ ≤ (t : ℝ))
    (hM' : 1 + α ≤ M') :
    P.real (⋃ m : ℤ, intervalEvent N M (v 0) B t ((m : ℝ) * B (t : ℝ) ^ 2)
      (M' + α * ((m.natAbs : ℝ) - 1))) ≤
      ((2 * C * Real.exp (c * α)) * (1 - Real.exp (-(c * α)))⁻¹) *
        Real.exp (-(c * M')) := by
  have hq0 : 0 ≤ Real.exp (-(c * α)) := (Real.exp_pos _).le
  have hca : 0 < c * α := mul_pos hc hα
  have hq1 : Real.exp (-(c * α)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hCexp : 0 ≤ C * (Real.exp (c * α) * Real.exp (-(c * M'))) :=
    mul_nonneg hC.le (by positivity)
  have hband : ∀ m : ℤ, P.real
      (intervalEvent N M (v 0) B t ((m : ℝ) * B (t : ℝ) ^ 2)
        (M' + α * ((m.natAbs : ℝ) - 1))) ≤
      (C * (Real.exp (c * α) * Real.exp (-(c * M')))) *
        (Real.exp (-(c * α))) ^ m.natAbs := by
    intro m
    have hαn : 0 ≤ α * (m.natAbs : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg _)
    have hu : 1 ≤ M' + α * ((m.natAbs : ℝ) - 1) := by
      have hmul : α * ((m.natAbs : ℝ) - 1) = α * (m.natAbs : ℝ) - α := by ring
      rw [hmul]
      linarith
    have hpen := hIP t ht ((m : ℝ) * B (t : ℝ) ^ 2)
      (M' + α * ((m.natAbs : ℝ) - 1)) hu
    rw [exp_linear_threshold_eq] at hpen
    simpa [mul_assoc] using hpen
  have hgeo := measureReal_bad_of_bands
    (D := C * (Real.exp (c * α) * Real.exp (-(c * M'))))
    hCexp hq0 hq1 (Bad := ⋃ m : ℤ, intervalEvent N M (v 0) B t ((m : ℝ) * B (t : ℝ) ^ 2)
      (M' + α * ((m.natAbs : ℝ) - 1))) (band := fun m =>
        intervalEvent N M (v 0) B t ((m : ℝ) * B (t : ℝ) ^ 2)
          (M' + α * ((m.natAbs : ℝ) - 1))) (Set.Subset.rfl) hband
  calc
    P.real (⋃ m : ℤ, intervalEvent N M (v 0) B t ((m : ℝ) * B (t : ℝ) ^ 2)
        (M' + α * ((m.natAbs : ℝ) - 1)))
      ≤ (2 * (C * (Real.exp (c * α) * Real.exp (-(c * M'))))) *
        (1 - Real.exp (-(c * α)))⁻¹ := hgeo
    _ = ((2 * C * Real.exp (c * α)) * (1 - Real.exp (-(c * α)))⁻¹) *
        Real.exp (-(c * M')) := by ring

/-- Choosing M' large makes the band-union probability bound at most τ. -/
lemma exists_intervalPenalty_band_union_small {C c α τ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hα : 0 < α) (hτ : 0 < τ) (L : ℝ) :
    ∃ M' : ℝ, max L (1 + α) ≤ M' ∧
      ((2 * C * Real.exp (c * α)) * (1 - Real.exp (-(c * α)))⁻¹) *
        Real.exp (-(c * M')) ≤ τ := by
  have hq0 : 0 ≤ Real.exp (-(c * α)) := (Real.exp_pos _).le
  have hca : 0 < c * α := mul_pos hc hα
  have hq1 : Real.exp (-(c * α)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hqpos : 0 < (1 - Real.exp (-(c * α)))⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
  let K : ℝ := (2 * C * Real.exp (c * α)) * (1 - Real.exp (-(c * α)))⁻¹
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hKτ : 0 < τ / K := div_pos hτ hKpos
  obtain ⟨M', hM'L, hM'exp⟩ := exists_large_exp_bound (C := 1) (c := c) (τ := τ / K)
    (L := max L (1 + α)) hc hKτ
  refine ⟨M', hM'L, ?_⟩
  have hKmul : K * Real.exp (-(c * M')) ≤ K * (τ / K) :=
    mul_le_mul_of_nonneg_left (by simpa using hM'exp) hKpos.le
  have hKτdiv : K * (τ / K) = τ := by field_simp
  have heq : ((2 * C * Real.exp (c * α)) * (1 - Real.exp (-(c * α)))⁻¹) *
      Real.exp (-(c * M')) = K * Real.exp (-(c * M')) := by rfl
  rw [heq]
  rwa [hKτdiv] at hKmul

end PhysicalScaleRatio

end TetrominoDeposition.Cell
