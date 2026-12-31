/-
Le Chen. T:sh-order. The path rule on j successive slabs: the input moves by a multiple of j
widths and the loss is at most a multiple of j heights, except at an exponential cost in j.
-/
module

public import TetrominoDeposition.Sh.InverseScale.GradientChain
public import TetrominoDeposition.Cell.TwoProfiles.Search.Chernoff
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell

universe u

attribute [local instance] wordSpace wordDiscrete

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {f : Counts → List ℤ} {s : Time}

/-- Markov's inequality for an additive function of the chain. -/
lemma chain_markov (h : Clocks P N) (hf : Measurable f) {φ : List ℤ → ℝ} (h0 : φ [] = 0)
    (ha : ∀ v w, φ (v ++ w) = φ v + φ w) {ρ : ℝ}
    (hρ : ∀ y, Integrable (fun ω => Real.exp (φ (f (anchorSlab (N ω) 0 s y)))) P ∧
      ∫ ω, Real.exp (φ (f (anchorSlab (N ω) 0 s y))) ∂P ≤ ρ) (j : ℕ) (y : ℤ) (z : ℝ) :
    P.real {ω | z ≤ φ (chain f s (N ω) j y)} ≤ ρ ^ j * Real.exp (-z) := by
  have ρ0 : 0 ≤ ρ := (integral_nonneg fun _ => (Real.exp_pos _).le).trans (hρ 0).2
  set ψ : List ℤ → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (φ w))
  have mψ : Measurable ψ := measurable_from_top
  have H := chain_moment h hf s (ψ := ψ) (by simp [ψ, h0])
    (fun v w => by simp only [ψ, ha, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le])
    (ρ := ENNReal.ofReal ρ) (fun y => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hρ y).1
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (hρ y).2) j y
  have mc : Measurable fun ω => ψ (chain f s (N ω) j y) :=
    mψ.comp ((chain_meas hf s j y).comp h.1)
  have M := (mul_meas_ge_le_lintegral (μ := P) mc (ENNReal.ofReal (Real.exp z))).trans H
  rw [← ENNReal.ofReal_pow ρ0] at M
  have M' := ENNReal.toReal_mono ENNReal.ofReal_ne_top M
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos z).le,
    ENNReal.toReal_ofReal (pow_nonneg ρ0 j)] at M'
  have hs : P.real {ω | z ≤ φ (chain f s (N ω) j y)} ≤
      (P {ω | ENNReal.ofReal (Real.exp z) ≤ ψ (chain f s (N ω) j y)}).toReal :=
    measureReal_mono fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hω)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos z), mul_comm]
  exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos z).le).trans M'

/-- What one slab gives: a mean input of the order of the width in the direction e, and an
exponential moment of the cost. -/
structure Step (P : Measure Ω) (N : Ω → Counts) (f : Counts → List ℤ) (s : Time)
    (e v B c C : ℝ) : Prop where
  meas : Measurable f
  exp_int : ∀ y, Integrable (fun ω => Real.exp (c * cost B v s (f (anchorSlab (N ω) 0 s y)))) P
  exp_le : ∀ y, ∫ ω, Real.exp (c * cost B v s (f (anchorSlab (N ω) 0 s y))) ∂P ≤ C
  sum_int : ∀ y, Integrable (fun ω => ((f (anchorSlab (N ω) 0 s y)).sum : ℝ)) P
  mean : ∀ y, c * B ^ 2 ≤ ∫ ω, e * ((f (anchorSlab (N ω) 0 s y)).sum : ℝ) ∂P

/-- The input and the loss of the chain. The constants depend on C and c only. -/
theorem chain_tails {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts)
      (f : Counts → List ℤ) (s : Time) (e v B : ℝ), Clocks P N → 0 < B → |e| = 1 →
      Step P N f s e v B c C → ∀ (j : ℕ) (y : ℤ),
      P.real {ω | e * ((chain f s (N ω) j y).sum : ℝ) ≤ c / 4 * (j * B ^ 2)} ≤
        Real.exp (-(δ * j)) ∧
      P.real {ω | A * (j * B) ≤ j * (s * v) - reward 1 (chain f s (N ω) j y)} ≤
        Real.exp (-(δ * j)) := by
  set l := min (c / 2) (c * c ^ 2 / (52 * C))
  have l0 : 0 < l := lt_min (half_pos hc) (by positivity)
  set δ := l * c / 4 with hδ
  have δ0 : 0 < δ := by positivity
  have hA : C * Real.exp (-(c * ((|Real.log C| + δ) / c))) ≤ Real.exp (-δ) := by
    rw [mul_div_cancel₀ _ hc.ne', neg_add, Real.exp_add, ← mul_assoc]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    calc C * Real.exp (-|Real.log C|) = Real.exp (Real.log C + -|Real.log C|) := by
          rw [Real.exp_add, Real.exp_log hC]
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [le_abs_self (Real.log C)])
  refine ⟨δ, (|Real.log C| + δ) / c, δ0, by positivity, ?_⟩
  set A := (|Real.log C| + δ) / c
  intro Ω _ P _ N f s e v B h hB he S j y
  have pw (x : ℝ) (hx : 0 ≤ x) (h : x ≤ Real.exp (-δ)) : x ^ j ≤ Real.exp (-(δ * j)) := by
    calc x ^ j ≤ Real.exp (-δ) ^ j := pow_le_pow_left₀ hx h j
      _ = Real.exp (-(δ * j)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  constructor
  · set φ : List ℤ → ℝ := fun w => -(l * (e * (w.sum : ℝ) / B ^ 2))
    have hρ (y : ℤ) : Integrable (fun ω => Real.exp (φ (f (anchorSlab (N ω) 0 s y)))) P ∧
        ∫ ω, Real.exp (φ (f (anchorSlab (N ω) 0 s y))) ∂P ≤ 1 - l * c / 2 := by
      have hle (w : List ℤ) : Real.exp (c * |e * (w.sum : ℝ) / B ^ 2|) ≤
          Real.exp (c * cost B v s w) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc.le)
        rw [abs_div, abs_mul, he, one_mul, abs_of_pos (by positivity : 0 < B ^ 2)]
        have : 0 ≤ max ((s : ℝ) * v - reward 1 w) 0 := le_max_right _ _
        exact le_add_of_nonneg_right (by positivity)
      have i₁ : Integrable (fun ω =>
          Real.exp (c * |e * ((f (anchorSlab (N ω) 0 s y)).sum : ℝ) / B ^ 2|)) P := by
        refine (S.exp_int y).mono' ?_ (Eventually.of_forall fun ω => ?_)
        · exact ((measurable_from_top
            (f := fun w : List ℤ => Real.exp (c * |e * (w.sum : ℝ) / B ^ 2|))).comp
              ((S.meas.comp (slab_meas 0 s y)).comp h.1)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hle _
      refine TwoProfiles.neg_exp_moment hc hc hC
        (((S.sum_int y).const_mul e).div_const _) ?_ i₁
        ((integral_mono i₁ (S.exp_int y) fun ω => hle _).trans (S.exp_le y))
        l0 (min_le_left _ _) (min_le_right _ _)
      rw [integral_div, le_div_iff₀ (by positivity)]
      exact S.mean y
    have ρ0 : 0 ≤ 1 - l * c / 2 :=
      (integral_nonneg fun _ => (Real.exp_pos _).le).trans (hρ 0).2
    have H := chain_markov h S.meas (φ := φ) (by simp [φ])
      (fun v w => by simp only [φ, List.sum_append]; push_cast; ring) hρ j y (-(δ * j))
    refine (measureReal_mono fun ω hω => ?_).trans (H.trans ?_)
    · have hω : e * ((chain f s (N ω) j y).sum : ℝ) / B ^ 2 ≤ c / 4 * j := by
        rw [div_le_iff₀ (by positivity)]
        exact le_of_le_of_eq hω (by ring)
      have := mul_le_mul_of_nonneg_left hω l0.le
      change -(δ * j) ≤ -(l * _)
      rw [hδ]
      linarith
    · have h₁ : 1 - l * c / 2 ≤ Real.exp (-(2 * δ)) := by
        have := Real.add_one_le_exp (-(2 * δ))
        rw [hδ] at this ⊢
        linarith
      calc (1 - l * c / 2) ^ j * Real.exp (-(-(δ * j)))
          ≤ Real.exp (-(2 * δ)) ^ j * Real.exp (-(-(δ * j))) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ρ0 h₁ j) (Real.exp_pos _).le
        _ = Real.exp (-(δ * j)) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  · set φ : List ℤ → ℝ := fun w => -(c * (reward 1 w / B))
    have hρ (y : ℤ) : Integrable (fun ω => Real.exp (φ (f (anchorSlab (N ω) 0 s y)))) P ∧
        ∫ ω, Real.exp (φ (f (anchorSlab (N ω) 0 s y))) ∂P ≤
          C * Real.exp (-(c * (s * v / B))) := by
      have hle (w : List ℤ) : Real.exp (φ w) ≤
          Real.exp (c * cost B v s w) * Real.exp (-(c * (s * v / B))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h₁ : (s * v - reward 1 w) / B ≤ cost B v s w := by
          have := div_le_div_of_nonneg_right (le_max_left ((s : ℝ) * v - reward 1 w) 0) hB.le
          exact this.trans (le_add_of_nonneg_left (by positivity))
        have h₂ := mul_le_mul_of_nonneg_left h₁ hc.le
        rw [sub_div, mul_sub] at h₂
        change -(c * (reward 1 w / B)) ≤ _
        linarith
      have i₁ := (S.exp_int y).mul_const (Real.exp (-(c * (s * v / B))))
      have i₂ : Integrable (fun ω => Real.exp (φ (f (anchorSlab (N ω) 0 s y)))) P := by
        refine i₁.mono' ?_ (Eventually.of_forall fun ω => ?_)
        · exact ((measurable_from_top (f := fun w : List ℤ => Real.exp (φ w))).comp
            ((S.meas.comp (slab_meas 0 s y)).comp h.1)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hle _
      refine ⟨i₂, (integral_mono i₂ i₁ fun ω => hle _).trans ?_⟩
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (S.exp_le y) (Real.exp_pos _).le
    have H := chain_markov h S.meas (φ := φ) (by simp [φ, reward])
      (fun v w => by simp only [φ, reward_append]; ring) hρ j y
      (c * (A * j) - j * (c * (s * v / B)))
    refine (measureReal_mono fun ω hω => ?_).trans (H.trans ?_)
    · have hω : A * j ≤ (j * (s * v) - reward 1 (chain f s (N ω) j y)) / B := by
        rw [le_div_iff₀ hB]
        exact le_of_eq_of_le (by ring) hω
      have := mul_le_mul_of_nonneg_left hω hc.le
      rw [sub_div, mul_sub] at this
      change _ ≤ -(c * _)
      have e' : c * (j * (s * v) / B) = j * (c * (s * v / B)) := by ring
      rw [e'] at this
      linarith
    · refine le_of_eq_of_le ?_ (pw (C * Real.exp (-(c * A))) (by positivity) hA)
      rw [mul_pow, mul_pow, ← Real.exp_natCast_mul,
        ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring

end TetrominoDeposition.Sh.InverseScale
