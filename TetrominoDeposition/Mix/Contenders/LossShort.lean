/-
Le Chen. A part of L:mix-a53: the largest free score over a short
interval of starts. Its shortfall below t g, divided by A, has a mean of at least a constant
and an exponential moment, hence a strict exponential loss. The constants are common to all
fractions. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Contenders.LossMean
public import TetrominoDeposition.Shells.Selected.DeficitStrict
public import TetrominoDeposition.Shells.Selected.Loss
public import TetrominoDeposition.Cell.SpatialOscillationClosure
public import TetrominoDeposition.Ages.KernelLaw
public import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Mix.Contenders

open Ages (Diagram)
open Shells.Selected

universe v

section OneDiagram

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The largest score with an end in F. -/
def topScore (t : ℝ) (F : Finset ℤ) (hF : F.Nonempty) (ω : S) : ℝ :=
  F.sup' hF fun j => X.score 0 t 0 j ω

lemma top_ae (t : ℝ) (F : Finset ℤ) (hF : F.Nonempty) :
    AEMeasurable (topScore X t F hF) X.law := by
  have e : topScore X t F hF = F.sup' hF fun j => X.score 0 t 0 j := by
    funext ω
    exact (Finset.sup'_apply (C := fun _ : S => ℝ) hF (fun j => X.score 0 t 0 j) ω).symm
  rw [e]
  exact Finset.sup'_induction hF _ (p := fun f => AEMeasurable f X.law)
    (fun _ hx _ hy => hx.sup hy) fun j _ => score_ae X t j

/-- Two scores in a window differ by at most the oscillation. -/
lemma top_near {t : ℝ} {F : Finset ℤ} (hF : F.Nonempty) {i : ℤ} {m : ℕ}
    (h : ∀ j ∈ F, |(j:ℝ) - i| ≤ m) (ω : S) :
    topScore X t F hF ω ≤ X.score 0 t 0 i ω +
      Gaussian.oscillation m i (fun j => X.score 0 t 0 j ω) := by
  refine Finset.sup'_le _ _ fun j hj => ?_
  obtain ⟨h1, h2⟩ := abs_le.1 (h j hj)
  have h3 : ((i - m : ℤ) : ℝ) ≤ j := by push_cast; linarith
  have h4 : (j:ℝ) ≤ ((i + m : ℤ) : ℝ) := by push_cast; linarith
  have := Cell.SpatialOscillation.inside (fun j => X.score 0 t 0 j ω)
    (Int.cast_le.mp h3) (Int.cast_le.mp h4)
  linarith [le_abs_self (X.score 0 t 0 j ω - X.score 0 t 0 i ω)]

/-- Both tails of the largest score, from the excess of the paths and the tail at one site. -/
lemma top_tail {c C t A : ℝ} (ht : 0 ≤ t)
    (h1 : ∀ z : ℝ, 0 < z → ∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ 2 * A ^ 2 →
      X.law.real (X.excess 0 t (1 / A) A 0 t z i j) ≤ C * Real.exp (-(c * z)))
    (h2 : ∀ z : ℝ, 0 < z → X.law.real {ω | z * A < |X.score 0 t 0 0 ω - t * X.speed 0|} ≤
      C * Real.exp (-(c * z)))
    (hA : 0 < A) {F : Finset ℤ} (hF : F.Nonempty)
    (hJ : ∀ i ∈ F, ∀ j ∈ F, |(i:ℝ) - j| ≤ 2 * A ^ 2) {z : ℝ} (hz : 0 < z) :
    X.law.real {ω | z < |(t * X.speed 0 - topScore X t F hF ω) / A|} ≤
      2 * C * Real.exp (-(c * z)) := by
  have := X.prob
  obtain ⟨i, hi⟩ := hF
  have hm : MeasurableSet {s : ℝ | z * A < |s - t * X.speed 0|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have e : X.law.real {ω | z * A < |X.score 0 t 0 i ω - t * X.speed 0|} =
      X.law.real {ω | z * A < |X.score 0 t 0 0 ω - t * X.speed 0|} :=
    congrArg ENNReal.toReal ((X.score_law Speed.lineInput 0 t 0 i).measure_mem_eq hm)
  have lo := F.min'_mem ⟨i, hi⟩
  have up := F.max'_mem ⟨i, hi⟩
  have b1 := h1 z hz _ _ (F.min'_le _ up) ((le_abs_self _).trans (hJ _ up _ lo))
  have b2 := e.trans_le (h2 z hz)
  have cover : X.law.real {ω | z < |(t * X.speed 0 - topScore X t F ⟨i, hi⟩ ω) / A|} ≤
      X.law.real (X.excess 0 t (1 / A) A 0 t z (F.min' ⟨i, hi⟩) (F.max' ⟨i, hi⟩) ∪
        {ω | z * A < |X.score 0 t 0 i ω - t * X.speed 0|}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [X.kernel_search] with ω hn hω
    change z < |(t * X.speed 0 - topScore X t F ⟨i, hi⟩ ω) / A| at hω
    rw [abs_div, abs_of_pos hA, lt_div_iff₀ hA] at hω
    rcases le_total (topScore X t F ⟨i, hi⟩ ω) (t * X.speed 0) with g | g
    · right
      rw [abs_of_nonneg (sub_nonneg.2 g)] at hω
      have k : X.score 0 t 0 i ω ≤ topScore X t F ⟨i, hi⟩ ω :=
        Finset.le_sup' (fun j => X.score 0 t 0 j ω) hi
      change z * A < |X.score 0 t 0 i ω - t * X.speed 0|
      rw [abs_sub_comm]
      exact (hω.trans_le (sub_le_sub_left k _)).trans_le (le_abs_self _)
    · left
      rw [abs_of_nonpos (sub_nonpos.2 g)] at hω
      obtain ⟨j, hj, ej⟩ := Finset.exists_mem_eq_sup' ⟨i, hi⟩ fun j => X.score 0 t 0 j ω
      obtain ⟨x, hx⟩ := Ages.Diagram.score_winner hn.1 hn.2 0 t 0 j
      refine ⟨t, ⟨ht, le_rfl⟩, j, ⟨F.min'_le _ hj, F.le_max' _ hj⟩, x, _,
        by rw [sub_self]; exact hx, ?_⟩
      have k : topScore X t F ⟨i, hi⟩ ω = X.score 0 t 0 j ω := ej
      rw [k] at hω
      have : 0 ≤ 1 / A / 2 * |(x:ℝ) - j - 0 * t| := by positivity
      linarith
  exact cover.trans ((measureReal_union_le _ _).trans ((add_le_add b1 b2).trans_eq (by ring)))

end OneDiagram

/-- **L:mix-a53**, the exponential loss for the largest score over a short set of starts. -/
theorem short_loss (hS : UniformScale.{v}) (hR : UniformPowerRatio.{v})
    (hO : UniformFlatOscillation.{v}) (hT : UniformDisplacement.{v})
    (hD : UniformDeviation.{v}) :
    ∃ c K d₀ e rate t₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < d₀ ∧ 0 < e ∧ 0 < rate ∧ 1 ≤ t₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₀ ≤ t → IsScale X t A →
        (c * A ≤ t * X.speed 0 - ∫ ω, X.score 0 t 0 0 ω ∂X.law ∧
          t * X.speed 0 - ∫ ω, X.score 0 t 0 0 ω ∂X.law ≤ K * A) ∧
        ∀ (F : Finset ℤ) (hF : F.Nonempty), (∀ i ∈ F, ∀ j ∈ F, |(i:ℝ) - j| ≤ d₀ * A ^ 2) →
          Integrable (fun ω =>
            Real.exp (-rate * ((t * X.speed 0 - topScore X t F hF ω) / A))) X.law ∧
          ∫ ω, Real.exp (-rate * ((t * X.speed 0 - topScore X t F hF ω) / A)) ∂X.law ≤
            Real.exp (-e) := by
  obtain ⟨c, K, t₀, hc, hK, ht₀, hm⟩ := mean_deficit hS hR hT hD
  obtain ⟨O, hO⟩ := hO
  obtain ⟨_, r, C, _, hr, hC, hT⟩ := hT
  let O₁ := max (O 1) 1
  have hO₁ : 0 < O₁ := lt_max_of_lt_right one_pos
  let d₀ := min 1 ((c/(2*O₁))^2)
  have hd₀ : 0 < d₀ := lt_min one_pos (by positivity)
  have hU : 0 < max (2*C) 1 * Real.exp (r/2) / (1 - Real.exp (-(r/2))) :=
    div_pos (mul_pos (lt_max_of_lt_right one_pos) (Real.exp_pos _))
      (sub_pos.2 ((Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero))
  obtain ⟨e, rate, he, hrate, hs⟩ := deficit_strict.{v} (half_pos hr) (half_pos hc) hU
  refine ⟨c, K, d₀, e, rate, t₀, hc, hK, hd₀, he, hrate, ht₀, fun S _ X t A ht hA =>
    ⟨hm S X t A ht hA, fun F hF hJ => ?_⟩⟩
  have := X.prob
  have h1t : 1 ≤ t := ht₀.trans ht
  have ht0 : 0 ≤ t := zero_le_one.trans h1t
  have hA0 : 0 < A := one_pos.trans_le hA.1
  obtain ⟨T1, T2⟩ := hT S X t A h1t hA
  have tail (z : ℝ) (hz : 0 < z) := top_tail X ht0 T1
    (fun z hz => ((T2 t ht0 le_rfl).1 z hz).1) hA0 hF
    (fun i hi j hj => (hJ i hi j hj).trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans one_le_two) (sq_nonneg A))) hz
  have mV : AEMeasurable (fun ω => (t * X.speed 0 - topScore X t F hF ω) / A) X.law :=
    (aemeasurable_const.sub (top_ae X t F hF)).div_const _
  obtain ⟨E1, E2⟩ := Shells.SelectedInputs.exp_of_tail
    (continuous_abs.measurable.comp_aemeasurable mV) hr fun z hz => tail z (by linarith)
  have iV : Integrable (fun ω => (t * X.speed 0 - topScore X t F hF ω) / A) X.law := by
    refine (E1.const_mul (2/r)).mono' mV.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have h := Real.add_one_le_exp (r/2 * |(t * X.speed 0 - topScore X t F hF ω) / A|)
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hr]
    change _ ≤ 2 * Real.exp (r/2 * |(t * X.speed 0 - topScore X t F hF ω) / A|)
    linarith
  refine hs iV ?_ E1 E2
  -- the mean of the largest score
  obtain ⟨i, hi⟩ := id hF
  have iM : Integrable (topScore X t F hF) X.law := by
    refine ((integrable_const (t * X.speed 0)).sub (iV.const_mul A)).congr
      (Eventually.of_forall fun ω => ?_)
    change t * X.speed 0 - A * ((t * X.speed 0 - topScore X t F hF ω) / A) = _
    rw [mul_div_cancel₀ _ hA0.ne']
    ring
  have iG (j : ℤ) : Integrable (X.score 0 t 0 j) X.law :=
    X.score_integrable Speed.lineInput 0 t 0 j
  have eG : ∫ ω, X.score 0 t 0 i ω ∂X.law = ∫ ω, X.score 0 t 0 0 ω ∂X.law :=
    (X.score_law Speed.lineInput 0 t 0 i).integral_eq
  have near : ∫ ω, topScore X t F hF ω ∂X.law ≤ ∫ ω, X.score 0 t 0 0 ω ∂X.law + c*A/2 := by
    let m := ⌊d₀*A^2⌋₊
    have hF' (j : ℤ) (hj : j ∈ F) : |(j:ℝ) - i| ≤ m := by
      have eq : ((j-i).natAbs:ℝ) = |(j:ℝ)-i| := by
        rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      rw [← eq]
      exact Nat.cast_le.mpr (Nat.le_floor (eq.trans_le (hJ j hj i hi)))
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have : ∀ ω, topScore X t F hF ω ≤ X.score 0 t 0 i ω := fun ω =>
        Finset.sup'_le _ _ fun j hj => by
          have h := hF' j hj
          rw [h0, Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] at h
          have : j = i := by exact_mod_cast h
          rw [this]
      have := integral_mono iM (iG i) this
      rw [eG] at this
      linarith [mul_pos hc hA0]
    · obtain ⟨o1, o2⟩ := hO S X t ht0 1 m i le_rfl h0
      simp only [pow_one, Nat.cast_one] at o1 o2
      have h := integral_mono iM ((iG i).add o1) fun ω => top_near X hF hF' ω
      simp only [Pi.add_apply] at h
      rw [integral_add (iG i) o1, eG] at h
      have hw : (m:ℝ) ≤ d₀*A^2 := Nat.floor_le (by positivity)
      have hq : Real.sqrt m ≤ c/(2*O₁)*A := by
        rw [Real.sqrt_le_left (by positivity), mul_pow]
        exact hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      have h3 : O 1 * (m:ℝ)^((1:ℝ)/2) ≤ c*A/2 := by
        rw [← Real.sqrt_eq_rpow]
        refine (mul_le_mul_of_nonneg_right (le_max_left _ 1) (Real.sqrt_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left hq hO₁.le).trans_eq ?_)
        field_simp
      linarith
  have low := (hm S X t A ht hA).1
  rw [integral_div, integral_sub (integrable_const _) iM, integral_const, probReal_univ, one_smul,
    le_div_iff₀ hA0]
  linarith

end TetrominoDeposition.Mix.Contenders
