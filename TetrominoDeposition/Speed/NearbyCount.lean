/-
Le Chen. The count of the "Nearby slopes" step (Chapter 14) as a statement about three
integrable functions: E X ≤ 0, E Y ≤ 0, X + Y ≥ 2Z, E|Z| ≤ D and association at the level c =
E X give E|X| ≤ 18 D.
-/
module

public import TetrominoDeposition.Speed.LevelAssociation
public import TetrominoDeposition.Speed.AssociationProof

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Speed

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

/-- The count for a measurable X. -/
lemma count_meas {X Y Z : S → ℝ} {c D : ℝ} (mX : Measurable X) (hX : Integrable X P)
    (hY : Integrable Y P) (hZ : Integrable Z P) (hc : ∫ ω, X ω ∂P = c) (hXm : c ≤ 0)
    (hYm : ∫ ω, Y ω ∂P ≤ 0) (hsum : ∀ᵐ ω ∂P, 2 * Z ω ≤ X ω + Y ω)
    (hZD : ∫ ω, |Z ω| ∂P ≤ D)
    (hass : P.real {ω | c < X ω} * ∫ ω, Y ω ∂P ≤ ∫ ω in {ω | c < X ω}, Y ω ∂P) :
    ∫ ω, |X ω| ∂P ≤ 18 * D := by
  set A := {ω | c < X ω}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const mX
  set eY := ∫ ω, Y ω ∂P
  have hW : Integrable (fun ω => X ω + Y ω) P := hX.add hY
  have hWm : ∫ ω, (X ω + Y ω) ∂P = c + eY := by rw [integral_add hX hY, hc]
  -- E|X + Y| ≤ 4D
  have h1 : ∫ ω, |X ω + Y ω| ∂P ≤ 4 * D := by
    have hpt : ∀ᵐ ω ∂P, |X ω + Y ω| ≤ (X ω + Y ω) + 4 * |Z ω| := by
      filter_upwards [hsum] with ω hω
      rcases le_or_gt 0 (X ω + Y ω) with hw | hw
      · rw [abs_of_nonneg hw]; linarith [abs_nonneg (Z ω)]
      · rw [abs_of_neg hw]; linarith [neg_abs_le (Z ω)]
    have hZa : Integrable (fun ω => |Z ω|) P := hZ.abs
    calc ∫ ω, |X ω + Y ω| ∂P ≤ ∫ ω, ((X ω + Y ω) + 4 * |Z ω|) ∂P :=
          integral_mono_ae hW.abs (hW.add (hZa.const_mul 4)) hpt
      _ = (c + eY) + 4 * ∫ ω, |Z ω| ∂P := by
          rw [integral_add hW (hZa.const_mul 4), integral_const_mul, hWm]
      _ ≤ 4 * D := by linarith
  -- -c ≤ 2D
  have h2 : -c ≤ 2 * D := by
    have hlow : ∫ ω, (-2 * |Z ω|) ∂P ≤ ∫ ω, (X ω + Y ω) ∂P := by
      refine integral_mono_ae (hZ.abs.const_mul (-2)) hW ?_
      filter_upwards [hsum] with ω hω
      linarith [neg_abs_le (Z ω)]
    rw [integral_const_mul, hWm] at hlow
    linarith
  -- association at c: ∫_A (Y − eY) ≥ 0
  have hYA : ∫ ω in A, (Y ω - eY) ∂P = (∫ ω in A, Y ω ∂P) - P.real A * eY := by
    rw [integral_sub hY.integrableOn (integrable_const eY), setIntegral_const, smul_eq_mul]
  -- ∫_A (X − c) ≤ ∫_A (W − EW) ≤ ∫ |W − EW| ≤ 2 E|W| ≤ 8D
  set f := fun ω => (X ω + Y ω) - (c + eY)
  have hf : Integrable f P := hW.sub (integrable_const _)
  have hXA : ∫ ω in A, (X ω - c) ∂P ≤ ∫ ω in A, f ω ∂P := by
    have e : ∫ ω in A, f ω ∂P = ∫ ω in A, (X ω - c) ∂P + ∫ ω in A, (Y ω - eY) ∂P := by
      have i1 : Integrable (fun ω => X ω - c) P := hX.sub (integrable_const c)
      have i2 : Integrable (fun ω => Y ω - eY) P := hY.sub (integrable_const eY)
      rw [← integral_add i1.integrableOn i2.integrableOn]
      congr 1
      funext ω
      simp only [f]
      ring
    rw [e, hYA]
    linarith
  have hfA : ∫ ω in A, f ω ∂P ≤ 8 * D := by
    have k1 : ∫ ω in A, f ω ∂P ≤ ∫ ω in A, |f ω| ∂P :=
      setIntegral_mono hf.integrableOn hf.abs.integrableOn fun ω => le_abs_self (f ω)
    have k2 : ∫ ω in A, |f ω| ∂P ≤ ∫ ω, |f ω| ∂P :=
      setIntegral_le_integral hf.abs (ae_of_all _ fun ω => abs_nonneg (f ω))
    have k3 : ∫ ω, |f ω| ∂P ≤ ∫ ω, (|X ω + Y ω| + |c + eY|) ∂P :=
      integral_mono hf.abs (hW.abs.add (integrable_const _)) fun ω => abs_sub _ _
    rw [integral_add hW.abs (integrable_const _)] at k3
    simp only [integral_const, probReal_univ, one_smul] at k3
    have k4 : |c + eY| ≤ ∫ ω, |X ω + Y ω| ∂P := by
      rw [← hWm]; exact abs_integral_le_integral_abs
    linarith
  -- |X| ≤ 2 1_A (X − c) − X, since c ≤ 0
  have hpt : ∀ ω, |X ω| ≤ 2 * A.indicator (fun ω => X ω - c) ω - X ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have : c < X ω := hω
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem hω]
      have : X ω ≤ c := not_lt.1 hω
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hI : Integrable (fun ω => A.indicator (fun ω => X ω - c) ω) P :=
    (hX.sub (integrable_const c)).indicator hAm
  have h6 : ∫ ω, |X ω| ∂P ≤ 2 * ∫ ω in A, (X ω - c) ∂P - c := by
    have i3 : Integrable (fun ω => 2 * A.indicator (fun ω => X ω - c) ω - X ω) P :=
      (hI.const_mul 2).sub hX
    have := integral_mono hX.abs i3 hpt
    rwa [integral_sub (hI.const_mul 2) hX, integral_const_mul, integral_indicator hAm, hc]
      at this
  linarith

/-- The count for an integrable X (through a measurable version of X). -/
lemma count_eighteen {X Y Z : S → ℝ} {c D : ℝ} (hX : Integrable X P)
    (hY : Integrable Y P) (hZ : Integrable Z P) (hc : ∫ ω, X ω ∂P = c) (hXm : c ≤ 0)
    (hYm : ∫ ω, Y ω ∂P ≤ 0) (hsum : ∀ᵐ ω ∂P, 2 * Z ω ≤ X ω + Y ω)
    (hZD : ∫ ω, |Z ω| ∂P ≤ D)
    (hass : P.real {ω | c < X ω} * ∫ ω, Y ω ∂P ≤ ∫ ω in {ω | c < X ω}, Y ω ∂P) :
    ∫ ω, |X ω| ∂P ≤ 18 * D := by
  set X' := hX.aemeasurable.mk X
  have mX : Measurable X' := hX.aemeasurable.measurable_mk
  have eX : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  have hA := lt_set_ae eX c
  have eA : (fun ω => |X ω|) =ᵐ[P] (fun ω => |X' ω|) := eX.mono fun ω hω => by
    simp only [hω]
  rw [integral_congr_ae eA]
  refine count_meas mX (hX.congr eX) hY hZ (by rw [← integral_congr_ae eX]; exact hc) hXm hYm
    ?_ hZD ?_
  · filter_upwards [hsum, eX] with ω h1 h2
    rw [← h2]; exact h1
  · rw [← measureReal_congr hA, ← setIntegral_congr_set hA]
    exact hass

end TetrominoDeposition.Speed
