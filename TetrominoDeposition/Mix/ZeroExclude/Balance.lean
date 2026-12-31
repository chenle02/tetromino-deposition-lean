/-
Le Chen. From `ZeroStationary` to `ZeroExclusion`, two facts on random variables: an exponential
tail gives a second moment, and a variable of mean zero that is rarely low is rarely high.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroExclude

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The terms of the second moment. -/
def sqTerm (C c : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ 2 * (C * Real.exp (-(c * (n + 1))))

lemma sqTerm_sum (C : ℝ) {c : ℝ} (hc : 0 < c) : Summable (sqTerm C c) := by
  have h (k : ℕ) := Real.summable_pow_mul_exp_neg_nat_mul k hc
  have := (((h 2).add ((h 1).mul_left 4)).add ((h 0).mul_left 4)).mul_left (C * Real.exp (-c))
  refine this.congr fun n => ?_
  simp only [sqTerm]
  rw [show -(c * ((n : ℝ) + 1)) = -c + -c * n by ring, Real.exp_add]
  ring

/-- **An exponential tail on the scale D gives a second moment on the scale D.** -/
theorem tail_sq {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : Ω → ℝ) (D : ℝ),
    0 < D → AEStronglyMeasurable X P → (∀ ω, 0 ≤ X ω) →
      (∀ z : ℝ, 1 ≤ z → P.real {ω | z * D < X ω} ≤ C * Real.exp (-(c * z))) →
        Integrable (fun ω => X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P ≤ K * D ^ 2 := by
  have pos (n : ℕ) : 0 ≤ sqTerm C c n := by unfold sqTerm; positivity
  refine ⟨1 + ∑' n, sqTerm C c n,add_nonneg zero_le_one (tsum_nonneg pos),
    fun X D hD mX h0 tail => ?_⟩
  let F (n : ℕ) : Set Ω := {ω | ((n : ℝ) + 1) * D < X ω}
  let a (n : ℕ) : ℝ := D ^ 2 * ((n : ℝ) + 2) ^ 2
  have mF (n : ℕ) : NullMeasurableSet (F n) P :=
    nullMeasurableSet_lt aemeasurable_const mX.aemeasurable
  have point (ω : Ω) : ENNReal.ofReal (X ω ^ 2) ≤ ENNReal.ofReal (D ^ 2) +
      ∑' n, (F n).indicator (fun _ => ENNReal.ofReal (a n)) ω := by
    by_cases h1 : X ω ≤ D
    · exact (ENNReal.ofReal_le_ofReal (by have := h0 ω; gcongr)).trans le_self_add
    · push Not at h1
      have hu : 1 < X ω / D := (one_lt_div hD).mpr h1
      obtain ⟨n,hn⟩ : ∃ n : ℕ, ⌈X ω / D⌉₊ = n + 2 := by
        have : 1 < ⌈X ω / D⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hu)
        exact ⟨⌈X ω / D⌉₊ - 2,by omega⟩
      have low : ((n : ℝ) + 1) < X ω / D := by
        have : n + 1 < ⌈X ω / D⌉₊ := by omega
        exact_mod_cast Nat.lt_ceil.mp this
      have up : X ω / D ≤ n + 2 := by
        have := Nat.le_ceil (X ω / D)
        rw [hn] at this
        exact_mod_cast this
      have hF : ω ∈ F n := (lt_div_iff₀ hD).mp low
      have hX : X ω ≤ (n + 2) * D := (div_le_iff₀ hD).mp up
      refine le_trans ?_ (le_add_left (_root_.le_tsum _ n))
      rw [indicator_of_mem hF]
      refine ENNReal.ofReal_le_ofReal ?_
      calc X ω ^ 2 ≤ (((n : ℝ) + 2) * D) ^ 2 := by have := h0 ω; gcongr
        _ = a n := by simp only [a]; ring
  have total : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P ≤
      ENNReal.ofReal ((1 + ∑' n, sqTerm C c n) * D ^ 2) := by
    refine (lintegral_mono point).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun n => aemeasurable_const.indicator₀ (mF n)]
    have term (n : ℕ) : ∫⁻ ω, (F n).indicator (fun _ => ENNReal.ofReal (a n)) ω ∂P ≤
        ENNReal.ofReal (D ^ 2 * sqTerm C c n) := by
      refine (lintegral_indicator_const_le _ _).trans ?_
      have ha : 0 ≤ a n := by positivity
      rw [← ofReal_measureReal (measure_ne_top P (F n)), ← ENNReal.ofReal_mul ha]
      refine ENNReal.ofReal_le_ofReal ?_
      have := tail (n + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      calc a n * P.real (F n) ≤ a n * (C * Real.exp (-(c * (n + 1)))) := by gcongr
        _ = _ := by simp only [a, sqTerm]; ring
    refine (add_le_add_right (_root_.tsum_le_tsum term) _).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (sq_nonneg _) (pos n))
      ((sqTerm_sum C hc).mul_left _), ← ENNReal.ofReal_add (sq_nonneg _)
      (tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (pos n)), tsum_mul_left]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have int : Integrable (fun ω => X ω ^ 2) P := by
    refine ⟨mX.pow 2,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact total.trans_lt ENNReal.ofReal_lt_top
  refine ⟨int,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
    int.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top total).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (add_nonneg zero_le_one (tsum_nonneg pos)) (sq_nonneg _)))

/-- **Mean zero, a second moment below, and rarely low: then rarely high.** -/
theorem balance {M ε δ : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ e r δ₁ : ℝ, 0 < e ∧ 0 < r ∧ 0 < δ₁ ∧ ∀ (D : ℝ) (Y ρ X : Ω → ℝ), 0 < D → Integrable Y P →
      ∫ ω, Y ω ∂P = 0 → Integrable ρ P → (∀ ω, 0 ≤ ρ ω) → ∫ ω, ρ ω ∂P ≤ r * D →
      Integrable (fun ω => X ω ^ 2) P → ∫ ω, X ω ^ 2 ∂P ≤ M * D ^ 2 →
      (∀ᵐ ω ∂P, -X ω ≤ Y ω) → P.real {ω | Y ω + ρ ω ≤ -(e * D)} ≤ δ₁ →
        P.real {ω | ε * D < Y ω + ρ ω} ≤ δ := by
  let κ := ε * δ / 4
  have hκ : 0 < κ := by positivity
  let a := (M + 1) / κ
  have ha : 0 < a := by positivity
  let e := κ / 2
  let d := κ / (2 * a)
  have he : 0 < e := by positivity
  have hd : 0 < d := by positivity
  refine ⟨e,min κ (e * d),d,he,lt_min hκ (mul_pos he hd),hd,
    fun D Y ρ X hD iY zero iρ ρ0 small iX size below low => ?_⟩
  let G : Set Ω := {ω | Y ω < -(2 * e * D)}
  have pG : P.real G ≤ 2 * d := by
    have sub : G ⊆ {ω | Y ω + ρ ω ≤ -(e * D)} ∪ {ω | e * D ≤ ρ ω} := by
      intro ω hω
      have hω' : Y ω < -(2 * e * D) := hω
      by_cases h : e * D ≤ ρ ω
      · exact .inr h
      · exact .inl (show Y ω + ρ ω ≤ -(e * D) by push Not at h; linarith)
    have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P ρ0) iρ (e * D)
    have : P.real {ω | e * D ≤ ρ ω} ≤ d := by
      have h₁ : e * D * P.real {ω | e * D ≤ ρ ω} ≤ e * D * d :=
        mk.trans (small.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le).trans_eq
          (by ring)))
      exact le_of_mul_le_mul_left h₁ (mul_pos he hD)
    calc P.real G ≤ P.real ({ω | Y ω + ρ ω ≤ -(e * D)} ∪ {ω | e * D ≤ ρ ω}) := measureReal_mono sub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ 2 * d := by linarith
  let H := toMeasurable P G
  have mH : MeasurableSet H := measurableSet_toMeasurable _ _
  have pH : P.real H ≤ 2 * d := by
    rw [measureReal_def, measure_toMeasurable]; exact pG
  let B : Ω → ℝ := fun ω => 2 * e * D + H.indicator (fun _ => a * D) ω + X ω ^ 2 / (a * D)
  have iB : Integrable B P :=
    ((integrable_const _).add ((integrable_const _).indicator mH)).add (iX.div_const _)
  have mB : ∫ ω, B ω ∂P ≤ 3 * κ * D := by
    have e₁ : ∫ ω, B ω ∂P = 2 * e * D + P.real H * (a * D) + (∫ ω, X ω ^ 2 ∂P) / (a * D) := by
      have f₁ := integral_add ((integrable_const (μ := P) (2 * e * D)).add
        ((integrable_const (a * D)).indicator mH)) (iX.div_const (a * D))
      have f₂ := integral_add (integrable_const (μ := P) (2 * e * D))
        ((integrable_const (a * D)).indicator mH)
      simp only [Pi.add_apply] at f₁ f₂
      simp only [B]
      rw [f₁, f₂, integral_indicator_const _ mH, integral_div]
      simp
    have aD : 0 < a * D := mul_pos ha hD
    have h₁ : P.real H * (a * D) ≤ κ * D := by
      calc _ ≤ 2 * d * (a * D) := by gcongr
        _ = κ * D := by simp only [d]; field_simp
    have h₂ : (∫ ω, X ω ^ 2 ∂P) / (a * D) ≤ κ * D := by
      rw [div_le_iff₀ aD]
      calc _ ≤ M * D ^ 2 := size
        _ ≤ (M + 1) * D ^ 2 := by gcongr; linarith
        _ = κ * D * (a * D) := by simp only [a]; field_simp
    rw [e₁]
    have : 2 * e * D = κ * D := by simp only [e]; ring
    linarith
  have nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω + B ω + ρ ω := by
    filter_upwards [below] with ω hω
    have aD : 0 < a * D := mul_pos ha hD
    have h₁ : 0 ≤ X ω ^ 2 / (a * D) := by positivity
    have h₂ := ρ0 ω
    have h₃ : 0 < 2 * e * D := by positivity
    by_cases h : ω ∈ H
    · have : B ω = 2 * e * D + a * D + X ω ^ 2 / (a * D) := by simp [B, h]
      have h₄ : X ω ≤ a * D + X ω ^ 2 / (a * D) := by
        rcases le_total (X ω) (a * D) with h₅ | h₅
        · linarith
        · have : X ω ≤ X ω ^ 2 / (a * D) := by
            rw [le_div_iff₀ aD, sq]
            exact mul_le_mul_of_nonneg_left h₅ (aD.le.trans h₅)
          linarith
      linarith
    · have : B ω = 2 * e * D + X ω ^ 2 / (a * D) := by simp [B, h]
      have h₄ : -(2 * e * D) ≤ Y ω := not_lt.mp fun h' => h (subset_toMeasurable P G h')
      linarith
  have iF : Integrable (fun ω => Y ω + B ω + ρ ω) P := (iY.add iB).add iρ
  have mF : ∫ ω, (Y ω + B ω + ρ ω) ∂P ≤ 4 * κ * D := by
    have e₁ := integral_add (iY.add iB) iρ
    have e₂ := integral_add iY iB
    simp only [Pi.add_apply] at e₁ e₂
    rw [e₁, e₂, zero]
    have := small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hD.le)
    linarith
  have mk := mul_meas_ge_le_integral_of_nonneg nonneg iF (ε * D)
  have sub : {ω | ε * D < Y ω + ρ ω} ⊆ {ω | ε * D ≤ Y ω + B ω + ρ ω} := by
    intro ω hω
    have hω' : ε * D < Y ω + ρ ω := hω
    have : 0 ≤ B ω := by
      have h₁ : 0 ≤ H.indicator (fun _ => a * D) ω := indicator_nonneg (fun _ _ => by positivity) _
      simp only [B]; positivity
    exact (show ε * D ≤ Y ω + B ω + ρ ω by linarith)
  refine (measureReal_mono sub).trans ?_
  have : ε * D * P.real {ω | ε * D ≤ Y ω + B ω + ρ ω} ≤ ε * D * δ :=
    (mk.trans mF).trans_eq (by simp only [κ]; ring)
  exact le_of_mul_le_mul_left this (mul_pos hε hD)

end TetrominoDeposition.Mix.ZeroExclude
