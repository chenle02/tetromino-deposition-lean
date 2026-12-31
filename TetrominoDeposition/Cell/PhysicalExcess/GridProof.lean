/-
Le Chen. The right-hand grid estimate at one age. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.GridSignal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical Gaussian Endgame

universe u

variable {α : unitInterval} {L D e ε : ℝ}

private lemma grid_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Bits}
    {v₀ h b C δ : ℝ} {t : Time} (hm : MarkedClocks α P N M)
    (he : 0 < e) (hb : 1 ≤ b) (hh : 0 < h) (hC : 0 < C)
    (hl : L ≤ e / 4 * (h * b)) (hc : C * Real.sqrt (e / 4 + 1) ≤ δ * (h * b))
    (ho : ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ,
      Moment P (fun ω => oscillation n j (gridFlat N M t ω)) 1 C (Real.sqrt n))
    (ht : (∫ ω, max (tilted N M v₀ h b t 0 ω - 1) 0 ∂P) ≤ δ) (z : ℝ) :
    e / 2 * P.real (physicalExcessSet N M v₀ b 0 t z L D e) ≤
      gridCount D e * (2 * δ) := by
  let I := Finset.range (gridCount D e)
  let F := fun k => gridSignal N M v₀ h b e t (rightSite z D e b k)
  let E := fun k => {ω | e / 2 ≤ F k ω}
  have hU : P.real (physicalExcessSet N M v₀ b 0 t z L D e) ≤
      P.real (⋃ k ∈ I, E k) := by
    apply real_event_le
    filter_upwards [search_event (cell_inputs hm).1] with ω hw hr
    obtain ⟨k,hk,hj⟩ := grid_detect hw.1 (zero_lt_one.trans_le hb) hh he hl hr
    exact mem_iUnion₂.mpr ⟨k,hk,hj⟩
  refine (mul_le_mul_of_nonneg_left
    (hU.trans (measureReal_biUnion_finset_le I E)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  have hn (k : ℕ) (ω : Ω) : 0 ≤ F k ω := by
    unfold F gridSignal
    exact add_nonneg (le_max_right _ _) (by positivity)
  calc
    _ ≤ ∑ _k ∈ I, 2 * δ := by
      refine Finset.sum_le_sum fun k _ => ?_
      obtain ⟨hi,hmom⟩ := grid_signal_moment hm he hb hh hC hc ho ht (rightSite z D e b k)
      exact (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall (hn k)) hi (e / 2)).trans hmom
    _ = _ := by simp [I,nsmul_eq_mul]

/-- The mesh size and all thresholds are selected before the clock space. -/
lemma grid_estimate_uniform (hF : FlatSpatialMoments.{u} α)
    (_hL : 0 < L) (_hD : 0 < D) (he : 0 < e) (hε : 0 < ε) :
    ∃ p₀ δ b₀ : ℝ, 1 ≤ p₀ ∧ 0 < δ ∧ 1 ≤ b₀ ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts} {M : Ω → Bits}, MarkedClocks α P N M →
      ∀ (v₀ h b : ℝ) (t : Time), 1 ≤ (t : ℝ) → b₀ ≤ b → 0 < h → p₀ ≤ h * b →
        (∫ ω, max (tilted N M v₀ h b t 0 ω - 1) 0 ∂P) ≤ δ →
        ∀ z : ℝ, P.real (physicalExcessSet N M v₀ b 0 t z L D e) ≤ ε := by
  obtain ⟨K,hK⟩ := hF
  obtain ⟨C,hC,hO⟩ := spatialOscillation.{u}.1 K 1 le_rfl
  have hN : 0 < (gridCount D e : ℝ) := by unfold gridCount; positivity
  let δ := e * ε / (4 * (gridCount D e : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨max 1 (max (L / (e / 4)) (C * Real.sqrt (e / 4 + 1) / δ)), δ, 1,
    le_max_left _ _,hδ,le_rfl,?_⟩
  intro Ω _ P _ N M hm v₀ h b t ht hb hh hp hmom z
  obtain ⟨hl,hc⟩ := max_le_iff.mp (max_le_iff.mp hp).2
  have hl' := (div_le_iff₀' (by positivity)).mp hl
  have hc' := (div_le_iff₀' hδ).mp hc
  have ho := hO Ω P (gridFlat N M t) (hK Ω P N M hm t ht)
  apply le_of_mul_le_mul_left _ (show 0 < e / 2 by positivity)
  refine (grid_sum hm he hb hh hC hl' hc' ho hmom z).trans_eq ?_
  unfold δ
  field_simp
  norm_num

lemma grid_estimate {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Bits}
    (hm : MarkedClocks α P N M) (hF : FlatSpatialMoments.{u} α)
    (hL : 0 < L) (hD : 0 < D) (he : 0 < e) (hε : 0 < ε) :
    ∃ p₀ δ b₀ : ℝ, 1 ≤ p₀ ∧ 0 < δ ∧ 1 ≤ b₀ ∧
      ∀ (v₀ h b : ℝ) (t : Time), 1 ≤ (t : ℝ) → b₀ ≤ b → 0 < h → p₀ ≤ h * b →
        (∫ ω, max (tilted N M v₀ h b t 0 ω - 1) 0 ∂P) ≤ δ →
        ∀ z : ℝ, P.real (physicalExcessSet N M v₀ b 0 t z L D e) ≤ ε := by
  obtain ⟨p,δ,b₀,hp,hδ,hb,H⟩ := grid_estimate_uniform hF hL hD he hε
  exact ⟨p,δ,b₀,hp,hδ,hb,H hm⟩

end TetrominoDeposition.Cell.PhysicalExcess
