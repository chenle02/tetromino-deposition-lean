/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/RuleMean.lean for the bar
with move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.RuleCross
public import TetrominoDeposition.Sh.UprightInverse.RuleTails
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v C c t₀ l : ℝ} {b : ℝ → ℝ} {t : Time}

/-! ### The change of the excess -/

lemma tiltAt_same (hL : AnchorLaws.{u}) (h : Clocks P N) (t : Time) (u : ℝ) (y : ℤ) :
    IdentDistrib (fun ω => tiltAt (N ω) t u y - u * y) (fun ω => tilt (N ω) t u) P P := by
  let f := fun X : AnchorField => (X 0 (initialWindow t)).2 .output u
  have mf : Measurable f := by fun_prop
  have e := ((hL (3/4) ⟨by norm_num, by norm_num⟩ Ω P N h).1 y).comp mf
  simp only [comp_def, f, Graphical.shift, zero_add] at e
  have h₁ : (fun ω => tiltAt (N ω) t u y - u * y) =ᵐ[P]
      fun ω => score (3/4) (N ω) full y (initialWindow t) .output u := by
    filter_upwards [good_ae h] with ω hn using incoming (ρ := (3/4)) hn full y (initialWindow t) u
  have m₁ : AEMeasurable (fun ω => tiltAt (N ω) t u y - u * y) P :=
    (((run_meas _ t y).comp h.1).sub_const _).aemeasurable
  have m₂ : AEMeasurable (fun ω => tilt (N ω) t u) P := ((tilt_meas t u).comp h.1).aemeasurable
  exact ((IdentDistrib.of_ae_eq m₁ h₁).trans e).trans
    (IdentDistrib.of_ae_eq m₂ (anchor_tilt h t u).symm).symm

lemma drift_mean {g : ℝ → ℝ} (hI : AnchorLayer.{u}) (hS : SpeedData.{u} g) (h : Clocks P N)
    (t : Time) (u : ℝ) (y : ℤ) :
    Integrable (fun ω => drift (N ω) t u y) P ∧ ∫ ω, drift (N ω) t u y ∂P = u * y := by
  have hL := hI.2.2.2.2.1
  have hM := hI.2.2.2.1
  have e₁ := tiltAt_same hL h t u y
  have e₂ := flat_same hL h t y
  have i₁ := (tilt_mean hS h t u).1
  have i₂ := flat_int hM h t
  have j₁ : Integrable (fun ω => tiltAt (N ω) t u y - u * y) P := e₁.integrable_iff.mpr i₁
  have j₂ : Integrable (fun ω => flat (N ω) t y) P := e₂.integrable_iff.mpr i₂
  have e : (fun ω => drift (N ω) t u y) = fun ω =>
      ((tiltAt (N ω) t u y - u * y) - flat (N ω) t y) -
        (tilt (N ω) t u - flat (N ω) t 0) + u * y := by
    funext ω
    unfold drift
    ring
  have iD := (j₁.sub j₂).sub (i₁.sub i₂)
  rw [e]
  refine ⟨iD.add (integrable_const _), ?_⟩
  have h₁ : ∫ ω, (((tiltAt (N ω) t u y - u * y) - flat (N ω) t y) -
        (tilt (N ω) t u - flat (N ω) t 0) + u * y) ∂P =
      ((∫ ω, (tiltAt (N ω) t u y - u * y) ∂P) - ∫ ω, flat (N ω) t y ∂P) -
        ((∫ ω, tilt (N ω) t u ∂P) - ∫ ω, flat (N ω) t 0 ∂P) + u * y := by
    have k₁ := integral_add (f := fun ω => ((tiltAt (N ω) t u y - u * y) - flat (N ω) t y) -
      (tilt (N ω) t u - flat (N ω) t 0)) iD (integrable_const (μ := P) (u * (y : ℝ)))
    have k₂ := integral_sub (f := fun ω => (tiltAt (N ω) t u y - u * y) - flat (N ω) t y)
      (g := fun ω => tilt (N ω) t u - flat (N ω) t 0) (j₁.sub j₂) (i₁.sub i₂)
    have k₃ := integral_sub j₁ j₂
    have k₄ := integral_sub i₁ i₂
    have k₅ : ∫ _ω : Ω, u * (y : ℝ) ∂P = u * y := by simp
    rw [k₁, k₂, k₃, k₄, k₅]
  rw [h₁, e₁.integral_eq, e₂.integral_eq]
  ring

/-- Markov's inequality for the change of the excess, on either side. -/
lemma drift_tail {g : ℝ → ℝ} (hI : AnchorLayer.{u}) (hS : SpeedData.{u} g) (h : Clocks P N)
    (t : Time) {u : ℝ} {y : ℤ} (h0 : ∀ n, good n → 0 ≤ drift n t u y) {k : ℝ} (hk : 0 < k)
    (hu : 0 < u * y) : P.real {ω | k * (u * y) < drift (N ω) t u y} ≤ 1 / k := by
  obtain ⟨hi, he⟩ := drift_mean hI hS h t u y
  have hm := mul_meas_ge_le_integral_of_nonneg (by
    filter_upwards [good_ae h] with ω hn using h0 _ hn) hi (k * (u * y))
  rw [he] at hm
  have h₁ : P.real {ω | k * (u * y) < drift (N ω) t u y} ≤
      P.real {ω | k * (u * y) ≤ drift (N ω) t u y} :=
    measureReal_mono fun ω (hω : _ < _) => hω.le
  refine h₁.trans ?_
  rw [le_div_iff₀ hk]
  refine le_of_mul_le_mul_left (a := u * y) ?_ hu
  linarith

/-! ### Flat winners -/

lemma stray_bound (h : Clocks P N) (hT : RootSpecTails P N v b C c t₀) (ht : t₀ ≤ (t : ℝ))
    (hB : 0 < b t) {z : ℝ} (hz : 1 ≤ z) (y : ℤ) :
    P.real {ω | stray (N ω) t y (4 * z * b t ^ 2)} ≤ 2 * C * Real.exp (-(c * z)) := by
  obtain ⟨h₁, h₂⟩ := hT t ht t le_rfl z hz
  have h₁ := (h₁ {y} (by
    rintro i rfl j rfl
    rw [sub_self, abs_zero]
    positivity)).2
  have h₂ := (h₂ y).2
  set E := {ω | inverseExcess (N ω) t {y} v (b t) z}
  set F := {ω | z * b t < (t : ℝ) * v - run (3/4) (N ω) full 0 0 t y}
  have hs : {ω | stray (N ω) t y (4 * z * b t ^ 2)} ≤ᵐ[P] (E ∪ F : Set Ω) := by
    filter_upwards [good_ae h] with ω hn (hω : stray _ _ _ _)
    have e : 4 * z * b t ^ 2 = 4 * (z * b t) / (1 / b t) := by
      field_simp
    rw [e] at hω
    rcases stray_cases (v := v) hn (by positivity) hω with h' | h'
    · exact .inr h'
    · exact .inl ((inverse_over _ _ _ _ _ _).mpr h')
  calc _ ≤ P.real (E ∪ F) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
    _ ≤ P.real E + P.real F := measureReal_union_le _ _
    _ ≤ _ := by linarith

lemma exp_small (C : ℝ) (hc : 0 < c) {e : ℝ} (he : 0 < e) :
    ∃ z : ℝ, 1 ≤ z ∧ C * Real.exp (-(c * z)) ≤ e := by
  have h : Tendsto (fun z : ℝ => C * Real.exp (-(c * z))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
  rw [mul_zero] at h
  obtain ⟨z, h₁, h₂⟩ := ((eventually_ge_atTop 1).and (h.eventually_lt_const he)).exists
  exact ⟨z, h₁, h₂.le⟩

/-! ### The mean -/

/-- The mean gap of the two choices. -/
theorem gap_mean {g : ℝ → ℝ} (hI : AnchorLayer.{u}) (hS : SpeedData.{u} g) {ε A p : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hp : 0 < p) (hc : 0 < c) :
    ∃ κ d : ℝ, 0 ≤ κ ∧ 0 < d ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ (b : ℝ → ℝ) (t₀ : ℝ) (t : Time),
          RootSpecTails P N v b C c t₀ → t₀ ≤ (t : ℝ) → 1 ≤ b t →
          p ≤ P.real {ω | ε * (A * b t) < spread (N ω) t (A / b t)} →
          Integrable (fun ω => ((pick (κ * b t) t true (N ω)).sum : ℝ)) P →
          Integrable (fun ω => ((pick (κ * b t) t false (N ω)).sum : ℝ)) P →
          d * b t ^ 2 ≤ ∫ ω, ((pick (κ * b t) t true (N ω)).sum : ℝ) ∂P -
            ∫ ω, ((pick (κ * b t) t false (N ω)).sum : ℝ) ∂P := by
  obtain ⟨z, hz, hsmall⟩ := exp_small (2 * C) hc (show 0 < p / 12 by positivity)
  set k := 8 / p with hk
  have k0 : 0 < k := by positivity
  set κ := A * (16 * z + 2) * (1 + k) with hκ
  have κ0 : 0 ≤ κ := by positivity
  set d := min (ε / 2) 1 with hd
  have d0 : 0 < d := lt_min (by positivity) zero_lt_one
  refine ⟨κ, d * (p / 2), κ0, by positivity, ?_⟩
  intro Ω _ P _ N h b t₀ t hT ht hB hprob iT iF
  set B := b t with hBd
  have B0 : 0 < B := by linarith
  have B1 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set l := A / B with hl
  have l0 : 0 < l := by positivity
  set m := ⌈(8 * z + 1) * B ^ 2⌉₊ with hm
  have m₁ : (8 * z + 1) * B ^ 2 ≤ m := Nat.le_ceil _
  have m₂ : (m : ℝ) ≤ (8 * z + 2) * B ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (8 * z + 1) * B ^ 2 by positivity)
    linarith
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) m₁
  have lB : l * B ^ 2 = A * B := by rw [hl]; field_simp
  let R := 4 * z * B ^ 2
  let D := k * (l * m)
  have hR : 0 ≤ 2 * R := by simp only [R]; positivity
  have hAκ : max (l * (m + 2 * R)) D ≤ κ * B := by
    have h₁ : l * (m + 2 * R) ≤ A * (16 * z + 2) * B := by
      have := mul_le_mul_of_nonneg_left (show m + 2 * R ≤ (16 * z + 2) * B ^ 2 by
        simp only [R]; linarith) l0.le
      calc _ ≤ _ := this
        _ = (16 * z + 2) * (l * B ^ 2) := by ring
        _ = _ := by rw [lB]; ring
    have h₂ : l * m ≤ A * (16 * z + 2) * B :=
      le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) l0.le) h₁
    have h₃ : 0 ≤ A * (16 * z + 2) * B := by positivity
    have h₄ := mul_le_mul_of_nonneg_left h₂ k0.le
    have e : κ * B = A * (16 * z + 2) * B + k * (A * (16 * z + 2) * B) := by rw [hκ]; ring
    rw [e]
    exact max_le (by nlinarith) (by simp only [D]; linarith)
  let S := {ω | ε * (A * B) < spread (N ω) t l}
  let E₀ := {ω | stray (N ω) t 0 R}
  let E₁ := {ω | stray (N ω) t m R}
  let E₂ := {ω | stray (N ω) t (-m) R}
  let E₃ := {ω | D < drift (N ω) t l m}
  let E₄ := {ω | D < drift (N ω) t (-l) (-m)}
  let X := fun ω => ((pick (κ * B) t true (N ω)).sum : ℝ) - (pick (κ * B) t false (N ω)).sum
  let G := {ω | d * B ^ 2 ≤ X ω}
  have hs : S ≤ᵐ[P] (G ∪ (E₀ ∪ (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)))) : Set Ω) := by
    filter_upwards [good_ae h] with ω hn (hω : _ < _)
    by_contra hh
    simp only [mem_union, not_or] at hh
    obtain ⟨n₀, n₁, n₂, n₃, n₄, n₅⟩ := hh
    obtain ⟨cs, ds, hcs, hds, hx⟩ := apart hn l0 hω n₁ n₂ n₃ (not_lt.mp n₄) (not_lt.mp n₅) hAκ
      (by positivity)
    refine n₀ (le_trans ?_ (hx.trans (pick_gap hn (by positivity) hcs hds)))
    refine le_min ?_ ?_
    · have e : ε * (A * B) / (2 * l) = ε / 2 * B ^ 2 := by
        rw [← lB]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    · have := mul_le_mul_of_nonneg_right (min_le_right (ε / 2) 1) (sq_nonneg B)
      simp only [R]
      linarith
  have e₃ : P.real E₃ ≤ 1 / k := by
    have := drift_tail hI hS h t (u := l) (y := m) (fun n hn => drift_right hn l0.le t m) k0
      (by push_cast; positivity)
    simpa [E₃, D] using this
  have e₄ : P.real E₄ ≤ 1 / k := by
    have e : -l * ((-(m : ℤ) : ℤ) : ℝ) = l * m := by push_cast; ring
    have := drift_tail hI hS h t (u := -l) (y := -m) (fun n hn => drift_left hn l0.le t m) k0
      (by rw [e]; positivity)
    rwa [e] at this
  have e₀ (y : ℤ) : P.real {ω | stray (N ω) t y R} ≤ p / 12 :=
    (stray_bound h hT ht B0 hz y).trans hsmall
  have hu : P.real S ≤ P.real G + (P.real E₀ + (P.real E₁ + (P.real E₂ +
      (P.real E₃ + P.real E₄)))) := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
  have hk' : 1 / k = p / 8 := by rw [hk, one_div_div]
  have hG : p / 2 ≤ P.real G := by
    have h₀ := e₀ 0
    have h₁ := e₀ m
    have h₂ := e₀ (-m)
    rw [hk'] at e₃ e₄
    have : p ≤ P.real S := hprob
    linarith
  have hX0 : 0 ≤ᵐ[P] X := by
    filter_upwards [good_ae h] with ω hn
    have hq := (pick_spec hn (show 0 ≤ κ * B by positivity) t true).1
    exact (abs_nonneg _).trans (pick_gap hn (by positivity) hq hq)
  have hmk := mul_meas_ge_le_integral_of_nonneg hX0 (iT.sub iF) (d * B ^ 2)
  rw [← integral_sub iT iF]
  refine le_trans ?_ hmk
  have := mul_le_mul_of_nonneg_left hG (show 0 ≤ d * B ^ 2 by positivity)
  linarith

end TetrominoDeposition.Sh.Upright.Inverse
