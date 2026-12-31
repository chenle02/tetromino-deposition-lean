/-
Le Chen. The step comparison, last part: a unit evolution and a step evolution of rate two
have the same flat value at time one. The kernels of the second are read as a field, so that
every lemma of `EqualFlat.lean` on localized tests applies as it stands. Target.
-/
module

public import TetrominoDeposition.Goe.StepComparisonTarget
public import TetrominoDeposition.Goe.StepEqualSupply
public import TetrominoDeposition.Goe.StepEqualTelescope
public import TetrominoDeposition.Goe.EqualFlat
import TetrominoDeposition.Goe.Drift.Closure
import TetrominoDeposition.Goe.Jump.Finish

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.StepEqual

open Equal hiding mixed_self late_end join_second singles_eq

/-- A family of kernels as a field: the kernel from s to t is that of the duration t - s. -/
def asField {Ω : Type} (k : ℝ → Ω → ℝ → ℝ → ℝ) (ω : Ω) : Field := fun s x t y => k (t - s) ω x y

lemma stepsOf_asField {Ω : Type} (k : ℝ → Ω → ℝ → ℝ → ℝ) : stepsOf (asField k) = k := by
  funext h ω x y
  simp [stepsOf, step, asField]

/-- The comparison, with the steps of the second evolution written as those of a field. -/
theorem equal_steps (step : StepTarget) (tail : StepTailTarget) {Ω S₀ : Type} [MeasurableSpace Ω]
    [MeasurableSpace S₀] {P : Measure Ω} {P' : Measure S₀} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {K : Ω → Field} {K' : S₀ → Field} (u₁ : UnitEvolution P K)
    (u₂ : StepEvolution P' (stepsOf K') 2) :
    IdentDistrib (fun ω => forward (stepsOf K 1 ω) (fun _ => 0) 0)
      (fun s => forward (stepsOf K' 1 s) (fun _ => 0) 0) P P' := by
  obtain ⟨S, _, Q, B, _, hB'⟩ := Line.lineExistence 2
  have hB : TwoSidedMotion Q B := twoSidedMotion_iff.2 hB'
  have hy (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (B : S → ℝ → ℝ) (hB : TwoSidedMotion Q B) := hypotheses tail u₁ u₂ hB
  have sh₁ : Steps P (stepsOf K) := fun S _ Q _ B hB => (hy S Q B hB).first
  have sh₂ : Steps P' (stepsOf K') := fun S _ Q _ B hB => (hy S Q B hB).second
  have sc := step Ω S₀ S P P' Q _ _ B hB (hy S Q B hB)
  have cr := (hy S Q _ (twoSidedMotion_iff.2 (Line.line_neg hB'))).confinedReverse
  have pr := (hy S Q B hB).pair
  have m₁ : Measurable fun ω => fullOutput (stepsOf K 1 ω) (fun _ => 0) 0 := by
    have k := (sh₁ S Q B hB).kernel
    have e : (fun ω => fullOutput (stepsOf K 1 ω) (fun _ => 0) 0) =
        fun ω => out (stepsOf K 1 ω) (fun _ => 0) 0 :=
      funext fun ω => full_eq_out (k.continuous 1 one_pos le_rfl ω) continuous_const 0
    rw [e]
    exact (measurable_pi_apply 0).comp
      (out_meas (H := fun _ _ => 0) (k.measurable 1 one_pos le_rfl) measurable_const)
  have m₂ : Measurable fun ω => fullOutput (stepsOf K' 1 ω) (fun _ => 0) 0 := by
    have k := (sh₂ S Q B hB).kernel
    have e : (fun ω => fullOutput (stepsOf K' 1 ω) (fun _ => 0) 0) =
        fun ω => out (stepsOf K' 1 ω) (fun _ => 0) 0 :=
      funext fun ω => full_eq_out (k.continuous 1 one_pos le_rfl ω) continuous_const 0
    rw [e]
    exact (measurable_pi_apply 0).comp
      (out_meas (H := fun _ _ => 0) (k.measurable 1 one_pos le_rfl) measurable_const)
  suffices H : ∀ ψ : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzWith L ψ) → HasCompactSupport ψ →
      ∫ ω, ψ (fullOutput (stepsOf K 1 ω) (fun _ => 0) 0) ∂P =
        ∫ ω, ψ (fullOutput (stepsOf K' 1 ω) (fun _ => 0) 0) ∂P' by
    refine ⟨m₁.aemeasurable, m₂.aemeasurable, law_of_tests fun ψ hψ cψ => ?_⟩
    have c : Continuous ψ := hψ.choose_spec.continuous
    have a := integral_map (μ := P) m₁.aemeasurable (f := ψ) c.aestronglyMeasurable
    have b := integral_map (μ := P') m₂.aemeasurable (f := ψ) c.aestronglyMeasurable
    exact a.trans ((H ψ hψ cψ).trans b.symm)
  intro ψ hψ cψ
  obtain ⟨L, lψ⟩ := hψ
  have cont := lψ.continuous
  obtain ⟨M, hM⟩ := cψ.exists_bound_of_continuous cont
  have hM' (z : ℝ) : |ψ z| ≤ M := hM z
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  let θ : (Fin 1 → ℝ) → ℝ := fun v => ψ (v 0)
  have T : Test θ M L := ⟨fun v => hM' _, fun v w => by
    have := lψ.dist_le_mul (v 0) (w 0)
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v - w) 0) L.2), L.2⟩
  have c0 : 0 < (L : ℝ) + 2 * M + 1 := by have := L.2; positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  set η := ε / 2 / (L + 2 * M + 1) with hηd
  have hη : 0 < η := by positivity
  have ηε : (L + 2 * M * (1 : ℕ)) * η ≤ ε / 2 := by
    have : (L + 2 * M + 1) * η = ε / 2 := by rw [hηd]; field_simp
    push_cast
    linarith
  obtain ⟨ρ₁, r1, n₁⟩ := near_flat (K := K) u₁.evolution.strip hη
  obtain ⟨ρ₂, r2, n₂⟩ := near_flat (K := K') u₂.strip hη
  let ρ := min ρ₁ ρ₂ / 2
  have ρ0 : 0 < ρ := by positivity
  have two : 2 * ρ = min ρ₁ ρ₂ := by simp only [ρ]; ring
  have out_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {K : Ω → Field} (sh : Steps P (stepsOf K)) {H : ℝ → ℝ} (cH : Continuous H) :
      AEMeasurable (fun ω (_ : Fin 1) => fullOutput (stepsOf K 1 ω) H 0) P := by
    have k := (sh S Q B hB).kernel
    have e : (fun ω => fullOutput (stepsOf K 1 ω) H 0) = fun ω => out (stepsOf K 1 ω) H 0 :=
      funext fun ω => full_eq_out (k.continuous 1 one_pos le_rfl ω) cH 0
    refine (measurable_pi_iff.2 fun _ => ?_).aemeasurable
    rw [e]
    exact (measurable_pi_apply 0).comp
      (out_meas (H := fun _ => H) (k.measurable 1 one_pos le_rfl) measurable_const)
  have near₁ (H : ℝ → ℝ) (cH : Continuous H) (h : ∀ x, |H x| ≤ 2 * ρ * (1 + x ^ 2)) :
      |∫ ω, ψ (fullOutput (stepsOf K 1 ω) H 0) ∂P -
        ∫ ω, ψ (fullOutput (stepsOf K 1 ω) (fun _ => 0) 0) ∂P| ≤ ε / 2 :=
    (sites_change T (out_ae sh₁ cH) (out_ae sh₁ continuous_const) hη fun _ => n₁ H fun x =>
      (h x).trans (mul_le_mul_of_nonneg_right (two ▸ min_le_left _ _) (by positivity))).trans ηε
  have near₂ (H : ℝ → ℝ) (cH : Continuous H) (h : ∀ x, |H x| ≤ 2 * ρ * (1 + x ^ 2)) :
      |∫ ω, ψ (fullOutput (stepsOf K' 1 ω) H 0) ∂P' -
        ∫ ω, ψ (fullOutput (stepsOf K' 1 ω) (fun _ => 0) 0) ∂P'| ≤ ε / 2 :=
    (sites_change T (out_ae sh₂ cH) (out_ae sh₂ continuous_const) hη fun _ => n₂ H fun x =>
      (h x).trans (mul_le_mul_of_nonneg_right (two ▸ min_le_right _ _) (by positivity))).trans ηε
  have t₁ := single_tendsto sh₁ hB ρ0 cont hM'
  have t₂ := single_tendsto sh₂ hB ρ0 cont hM'
  have same := tendsto_nhds_unique t₁ (t₂.congr fun n =>
    (singles_eq (m := n + 1) u₁.evolution u₂ sh₁ sh₂ hB pr cr sc (by omega) ⟨L, lψ⟩ cψ
      (window_lip ρ0 fun i => by unfold width; nlinarith [sq_nonneg ((site i : ℚ) : ℝ)])
      (window_compact fun i => width_pos ρ0 _) fun i => site i).symm)
  have l₁ := localized sh₁ hB ρ0 cont hM' near₁
  have l₂ := localized sh₂ hB ρ0 cont hM' near₂
  rw [same] at l₁
  have mp := mass_pos hB ρ0
  rw [abs_sub_comm] at l₁
  have z := (abs_sub_le _ _ _).trans (add_le_add l₁ l₂)
  rw [← mul_sub, abs_mul, abs_of_pos mp] at z
  rw [zero_add]
  refine le_of_mul_le_mul_left (z.trans_eq ?_) mp
  ring

/-- **The comparison of a unit evolution with a step evolution.** -/
theorem stepEqualAtOne : StepEqualAtOne := by
  intro Ω S _ _ P Q _ _ K k e₁ e₂
  have h := equal_steps Jump.step stepTail_holds e₁ (K' := asField k)
    (by rw [stepsOf_asField]; exact e₂)
  rw [stepsOf_asField] at h
  exact h

end TetrominoDeposition.Goe.StepEqual
