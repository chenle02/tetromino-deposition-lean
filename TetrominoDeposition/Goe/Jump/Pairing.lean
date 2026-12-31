/-
Le Chen. The two tests integrated over the common level, and the comparison of two profiles
that differ only on one cell. Book, Chapter 18.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Goe.Jump

/-- The product of the tests, integrated over the level. -/
def pairing (ψ : ℝ → ℝ) {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (a : ℝ) (v : Fin m → ℝ) : ℝ :=
  ∫ ζ : ℝ, φ (fun i => ζ + v i) * ψ (ζ + a)

lemma pairing_shift (ψ : ℝ → ℝ) {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (a c : ℝ) (v : Fin m → ℝ) :
    pairing ψ φ (a + c) (fun i => v i + c) = pairing ψ φ a v := by
  have := integral_add_right_eq_self (μ := volume)
    (fun ζ : ℝ => φ (fun i => ζ + v i) * ψ (ζ + a)) c
  rw [pairing, pairing, ← this]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [add_assoc, add_comm c]

/-- A bound and a radius for a compactly supported continuous function. -/
lemma compact_bounds {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ (∀ x, |f x| ≤ C) ∧ ∀ x, R < ‖x‖ → f x = 0 := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨|C| + 1, |R| + 1, by positivity, by positivity,
    fun x => (hC x).trans ((le_abs_self C).trans (by linarith)), fun x hx => ?_⟩
  by_contra h
  have := hR (subset_tsupport f h)
  rw [mem_closedBall_zero_iff] at this
  linarith [le_abs_self R]

/-- The bounds for the pairing. -/
theorem pairing_bounds {ψ : ℝ → ℝ} {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {L L' : ℝ≥0}
    (hψ : LipschitzWith L ψ) (cψ : HasCompactSupport ψ) (hφ : LipschitzWith L' φ)
    (cφ : HasCompactSupport φ) : ∃ C : ℝ, 0 < C ∧
      (∀ (a : ℝ) (v : Fin m → ℝ), Integrable fun ζ : ℝ => φ (fun i => ζ + v i) * ψ (ζ + a)) ∧
      (∀ (a : ℝ) (v : Fin m → ℝ), ∫ ζ : ℝ, |φ (fun i => ζ + v i) * ψ (ζ + a)| ≤ C) ∧
      (∀ (a : ℝ) (v : Fin m → ℝ), |pairing ψ φ a v| ≤ C) ∧
      ∀ (a a' : ℝ) (v v' : Fin m → ℝ) (δ : ℝ), (∀ i, |v i - v' i| ≤ δ) → 0 ≤ δ →
        |pairing ψ φ a v - pairing ψ φ a' v - (pairing ψ φ a v' - pairing ψ φ a' v')| ≤
          C * |a - a'| * δ := by
  obtain ⟨C₁, R, hC₁, hR, b₁, z₁⟩ := compact_bounds hψ.continuous cψ
  obtain ⟨C₂, -, hC₂, -, b₂, -⟩ := compact_bounds hφ.continuous cφ
  have cont (v : Fin m → ℝ) : Continuous fun ζ : ℝ => φ fun i => ζ + v i :=
    hφ.continuous.comp (by fun_prop)
  have contψ (a : ℝ) : Continuous fun ζ : ℝ => ψ (ζ + a) := hψ.continuous.comp (by fun_prop)
  -- the interval that carries the integrand
  have out (a ζ : ℝ) (h : ζ ∉ Icc (-R - a) (R - a)) : ψ (ζ + a) = 0 := by
    refine z₁ _ ?_
    rw [Real.norm_eq_abs, lt_abs]
    by_contra hc
    push Not at hc
    exact h ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have vol (a : ℝ) : volume.real (Icc (-R - a) (R - a)) = 2 * R := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have ind (a c : ℝ) : Integrable ((Icc (-R - a) (R - a)).indicator fun _ : ℝ => c) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp) (by simp))
  have indI (a c : ℝ) : ∫ ζ, (Icc (-R - a) (R - a)).indicator (fun _ : ℝ => c) ζ = 2 * R * c := by
    rw [integral_indicator_const _ measurableSet_Icc, vol, smul_eq_mul]
  have dom (a : ℝ) (v : Fin m → ℝ) (ζ : ℝ) : ‖φ (fun i => ζ + v i) * ψ (ζ + a)‖ ≤
      (Icc (-R - a) (R - a)).indicator (fun _ => C₂ * C₁) ζ := by
    by_cases h : ζ ∈ Icc (-R - a) (R - a)
    · rw [indicator_of_mem h, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (b₂ _) (b₁ _) (abs_nonneg _) hC₂.le
    · rw [indicator_of_notMem h, out a ζ h, mul_zero, norm_zero]
  have int (a : ℝ) (v : Fin m → ℝ) : Integrable fun ζ : ℝ => φ (fun i => ζ + v i) * ψ (ζ + a) :=
    (ind a _).mono' ((cont v).mul (contψ a)).aestronglyMeasurable (.of_forall (dom a v))
  refine ⟨2 * R * (C₂ * C₁) + 4 * R * (L * L') + 1, by positivity, int, fun a v => ?_,
    fun a v => ?_, fun a a' v v' δ hv hδ => ?_⟩
  · refine (integral_mono (int a v).abs (ind a _) (dom a v)).trans ?_
    rw [indI]
    have : 0 ≤ 4 * R * (L * L' : ℝ) := by positivity
    linarith
  · refine (norm_integral_le_of_norm_le (ind a _) (.of_forall (dom a v))).trans ?_
    rw [indI]
    have : 0 ≤ 4 * R * (L * L' : ℝ) := by positivity
    linarith
  · set c := (L * |a - a'|) * (L' * δ)
    have c0 : 0 ≤ c := by positivity
    have e : pairing ψ φ a v - pairing ψ φ a' v - (pairing ψ φ a v' - pairing ψ φ a' v') =
        ∫ ζ : ℝ, (φ (fun i => ζ + v i) - φ fun i => ζ + v' i) * (ψ (ζ + a) - ψ (ζ + a')) := by
      have i1 : Integrable fun ζ : ℝ => φ (fun i => ζ + v i) * ψ (ζ + a) -
          φ (fun i => ζ + v i) * ψ (ζ + a') := (int a v).sub (int a' v)
      have i2 : Integrable fun ζ : ℝ => φ (fun i => ζ + v' i) * ψ (ζ + a) -
          φ (fun i => ζ + v' i) * ψ (ζ + a') := (int a v').sub (int a' v')
      unfold pairing
      rw [← integral_sub (int a v) (int a' v), ← integral_sub (int a v') (int a' v'),
        ← integral_sub i1 i2]
      refine integral_congr_ae (.of_forall fun ζ => ?_)
      simp only
      ring
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((ind a c).add (ind a' c)) (.of_forall fun ζ => ?_)).trans
      ?_
    · have p1 : |ψ (ζ + a) - ψ (ζ + a')| ≤ L * |a - a'| := by
        have := hψ.dist_le_mul (ζ + a) (ζ + a')
        rwa [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub] at this
      have p2 : |φ (fun i => ζ + v i) - φ fun i => ζ + v' i| ≤ L' * δ := by
        have := hφ.dist_le_mul (fun i => ζ + v i) fun i => ζ + v' i
        rw [Real.dist_eq] at this
        refine this.trans (mul_le_mul_of_nonneg_left ?_ L'.2)
        refine (dist_pi_le_iff hδ).2 fun i => ?_
        rw [Real.dist_eq, add_sub_add_left_eq_sub]
        exact hv i
      have q (a : ℝ) : 0 ≤ (Icc (-R - a) (R - a)).indicator (fun _ : ℝ => c) ζ :=
        indicator_nonneg (fun _ _ => c0) _
      have main : ‖(φ (fun i => ζ + v i) - φ fun i => ζ + v' i) *
          (ψ (ζ + a) - ψ (ζ + a'))‖ ≤ c := by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul p1 p2 (abs_nonneg _) (by positivity)
      by_cases h : ζ ∈ Icc (-R - a) (R - a)
      · refine main.trans ?_
        simp only [Pi.add_apply, indicator_of_mem h]
        linarith [q a']
      · by_cases h' : ζ ∈ Icc (-R - a') (R - a')
        · refine main.trans ?_
          simp only [Pi.add_apply, indicator_of_mem h']
          linarith [q a]
        · rw [out a ζ h, out a' ζ h', sub_zero, mul_zero, norm_zero]
          exact add_nonneg (q a) (q a')
    · rw [integral_add' (ind a c) (ind a' c), indI, indI]
      have x0 : 0 ≤ |a - a'| * δ := by positivity
      have : 2 * R * c + 2 * R * c = 4 * R * (L * L') * (|a - a'| * δ) := by simp only [c]; ring
      rw [this, mul_assoc _ |a - a'| δ]
      refine mul_le_mul_of_nonneg_right ?_ x0
      have : 0 ≤ 2 * R * (C₂ * C₁) := by positivity
      linarith

/-! ### Two profiles that differ on one cell -/

/-- The maximum of A + U on E. -/
def peak {X : Type*} (E : Set X) (U A : X → ℝ) : ℝ := ⨆ x : E, A x + U x

/-- **The cell lemma.** Two profiles within Δ of H on E have maxima within 2Δ. If they agree off D
and the maxima differ, then the maximum of H + U on E is reached on D up to 2Δ. -/
theorem peak_cell {X : Type*} {E D : Set X} {U H A A' : X → ℝ} {Δ : ℝ} (hE : E.Nonempty)
    (bd : BddAbove ((fun x => H x + U x) '' E)) (hA : ∀ x ∈ E, |A x - H x| ≤ Δ)
    (hA' : ∀ x ∈ E, |A' x - H x| ≤ Δ) (off : ∀ x ∈ E, x ∉ D → A x = A' x) :
    |peak E U A - peak E U A'| ≤ 2 * Δ ∧
      (peak E U A ≠ peak E U A' → ∀ c, (∀ x ∈ E ∩ D, H x + U x ≤ c) →
        ∀ x ∈ E, H x + U x ≤ c + 2 * Δ) := by
  have := hE.to_subtype
  obtain ⟨b, hb⟩ := bd
  have ub (A : X → ℝ) (hA : ∀ x ∈ E, |A x - H x| ≤ Δ) :
      BddAbove (range fun x : E => A x + U x) := ⟨b + Δ, by
    rintro _ ⟨x, rfl⟩
    have h1 := hb (mem_image_of_mem _ x.2)
    have h2 := (abs_le.1 (hA x x.2)).2
    dsimp only at h1 ⊢
    linarith⟩
  have half (A A' : X → ℝ) (hA : ∀ x ∈ E, |A x - H x| ≤ Δ) (hA' : ∀ x ∈ E, |A' x - H x| ≤ Δ) :
      peak E U A ≤ peak E U A' + 2 * Δ := by
    refine ciSup_le fun x => ?_
    have h1 := le_ciSup (ub A' hA') x
    have h2 := (abs_le.1 (hA x x.2)).2
    have h3 := (abs_le.1 (hA' x x.2)).1
    change A' x + U x ≤ peak E U A' at h1
    linarith
  have strict (A A' : X → ℝ) (hA : ∀ x ∈ E, |A x - H x| ≤ Δ) (hA' : ∀ x ∈ E, |A' x - H x| ≤ Δ)
      (off : ∀ x ∈ E, x ∉ D → A x = A' x) (lt : peak E U A' < peak E U A) (c : ℝ)
      (hc : ∀ x ∈ E ∩ D, H x + U x ≤ c) (x : X) (hx : x ∈ E) : H x + U x ≤ c + 2 * Δ := by
    have le : peak E U A ≤ c + Δ := by
      by_contra h
      obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup (max_lt lt (not_le.1 h))
      by_cases hD : (y : X) ∈ D
      · have h1 := hc y ⟨y.2, hD⟩
        have h2 := (abs_le.1 (hA y y.2)).2
        have h3 := (le_max_right _ _).trans_lt hy
        linarith
      · have h1 := le_ciSup (ub A' hA') y
        have h3 := (le_max_left _ _).trans_lt hy
        rw [off y y.2 hD] at h3
        exact absurd h3 (not_lt.2 h1)
    have h1 := le_ciSup (ub A hA) ⟨x, hx⟩
    have h2 := (abs_le.1 (hA x hx)).1
    change A x + U x ≤ peak E U A at h1
    linarith
  refine ⟨abs_le.2 ⟨by linarith [half A' A hA' hA], by linarith [half A A' hA hA']⟩,
    fun ne c hc x hx => ?_⟩
  rcases lt_or_gt_of_ne ne with h | h
  · exact strict A' A hA' hA (fun x hx hD => (off x hx hD).symm) h c hc x hx
  · exact strict A A' hA hA' off h c hc x hx

end TetrominoDeposition.Goe.Jump
