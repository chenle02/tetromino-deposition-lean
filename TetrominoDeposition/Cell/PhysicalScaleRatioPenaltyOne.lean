/-
Le Chen. Geometric summation over spatial penalty bands and pointwise non-violation bounds
from intervalEvent. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

lemma measureReal_iUnion_nat_geom {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω} {K0 q : ℝ}
    (hK0 : 0 ≤ K0) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hE : ∀ n : ℕ, P.real (E n) ≤ K0 * q ^ n) :
    P.real (⋃ n : ℕ, E n) ≤ K0 * (1 - q)⁻¹ := by
  have hqpos : 0 < 1 - q := sub_pos.mpr hq1
  have hKpos : 0 ≤ K0 * (1 - q)⁻¹ := mul_nonneg hK0 (inv_nonneg.mpr hqpos.le)
  have hsum : HasSum (fun n : ℕ => K0 * q ^ n) (K0 * (1 - q)⁻¹) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq0 hq1).mul_left K0
  refine measureReal_iUnion_le_of_ennreal E hKpos ?_
  calc
    ∑' n : ℕ, P (E n) ≤ ∑' n : ℕ, ENNReal.ofReal (K0 * q ^ n) := by
      apply tsum_le_tsum
      intro n
      show P (E n) ≤ ENNReal.ofReal (K0 * q ^ n)
      have heq : P (E n) = ENNReal.ofReal (P.real (E n)) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [heq]
      exact ENNReal.ofReal_le_ofReal (hE n)
    _ = ENNReal.ofReal (∑' n : ℕ, K0 * q ^ n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hK0 (pow_nonneg hq0 n))
        hsum.summable).symm
    _ = ENNReal.ofReal (K0 * (1 - q)⁻¹) := by rw [hsum.tsum_eq]

lemma measureReal_bad_of_bands {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Bad : Set Ω} {band : ℤ → Set Ω} {D q : ℝ}
    (hD : 0 ≤ D) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsub : Bad ⊆ ⋃ m : ℤ, band m)
    (hband : ∀ m : ℤ, P.real (band m) ≤ D * q ^ m.natAbs) :
    P.real Bad ≤ (2 * D) * (1 - q)⁻¹ := by
  let E : ℕ → Set Ω := fun n => band (n : ℤ) ∪ band (-(n : ℤ))
  have hE : ∀ n : ℕ, P.real (E n) ≤ (2 * D) * q ^ n := by
    intro n
    have hb1 := hband (n : ℤ)
    have hb2 := hband (-(n : ℤ))
    simp only [Int.natAbs_natCast, Int.natAbs_neg] at hb1 hb2
    calc
      P.real (E n) ≤ P.real (band (n : ℤ)) + P.real (band (-(n : ℤ))) :=
        measureReal_union_le _ _
      _ ≤ D * q ^ n + D * q ^ n := add_le_add hb1 hb2
      _ = (2 * D) * q ^ n := by ring
  have hsub' : Bad ⊆ ⋃ n : ℕ, E n := by
    intro ω hω
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hsub hω)
    refine Set.mem_iUnion.mpr ⟨m.natAbs, ?_⟩
    have hm_eq : m = (m.natAbs : ℤ) ∨ m = -(m.natAbs : ℤ) := by omega
    rcases hm_eq with h | h
    · exact Or.inl (h ▸ hm)
    · exact Or.inr (by rw [h] at hm; exact hm)
  have hgeom := measureReal_iUnion_nat_geom (E := E) (by positivity : 0 ≤ (2 : ℝ) * D)
    hq0 hq1 hE
  exact (measureReal_mono hsub').trans hgeom

/-- Pointwise consequence of not lying in intervalEvent: every route reward on
an earlier cut r <= t into the output interval obeys the penalty inequality. -/
lemma intervalEvent_outside_bound {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Counts} {M : Ω → Bits} {v : ℝ} {B : ℝ → ℝ} {t : Time} {z u : ℝ}
    {ω : Ω} (hω : ω ∉ intervalEvent N M v B t z u) {r : Time} (hr : r ≤ t)
    {x y q : ℤ} (hy : |(y : ℝ) - z| ≤ B (t : ℝ) ^ 2)
    (hq : q ∈ weightsAt (N ω) (marks (M ω)) r t x y) :
    (q : ℝ) - ((t : ℝ) - (r : ℝ)) * v + |(x : ℝ) - y| / (2 * B (t : ℝ)) ≤ u * B (t : ℝ) := by
  apply le_of_not_gt
  intro hlt
  apply hω
  exact ⟨r, hr, x, y, q, hy, hq, hlt⟩

/-- The exponential factor of a threshold M' + α(n-1) separates into a constant
times exp(-(c M')) times q^n with q = exp(-(c α)). -/
lemma exp_linear_threshold_eq (c M' α : ℝ) (n : ℕ) :
    Real.exp (-(c * (M' + α * ((n : ℝ) - 1)))) =
      (Real.exp (c * α) * Real.exp (-(c * M'))) * (Real.exp (-(c * α))) ^ n := by
  have hpow : (Real.exp (-(c * α))) ^ n = Real.exp (-(c * α) * n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← Real.exp_add]
      congr 1
      push_cast
      ring
  rw [hpow, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Choose M' arbitrarily large while keeping a pure exponential upper bound. -/
lemma exists_large_exp_bound {C c τ L : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    ∃ M' : ℝ, L ≤ M' ∧ C * Real.exp (-(c * M')) ≤ τ := by
  have hlin : Tendsto (fun M' : ℝ => c * M') atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have hexp : Tendsto (fun M' : ℝ => Real.exp (-(c * M'))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hT : Tendsto (fun M' : ℝ => C * Real.exp (-(c * M'))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hexp
  have hev := (tendsto_order.1 hT).2 τ hτ
  obtain ⟨M', hM1, hM2⟩ := (hev.and (eventually_ge_atTop L)).exists
  exact ⟨M', hM2, hM1.le⟩

end PhysicalScaleRatio

end TetrominoDeposition.Cell
