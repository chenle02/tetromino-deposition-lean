/-
Le Chen. T:sh-order. At slope A/B the two tilted scores exceed twice the flat score by a
multiple of AB with a fixed probability: otherwise the tests of E:sh-scales-8 hold at this
slope and E:sh-scales-9 contradicts the convexity of the speed (Chapter 20).
-/
module

public import TetrominoDeposition.Sh.InverseScale.Allowance
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell

universe u

/-- The excess of the two tilted scores over the flat score. -/
def spread (n : Counts) (t : Time) (l : ℝ) : ℝ := tilt n t l + tilt n t (-l) - 2 * flat n t 0

lemma spread_meas (t : Time) (l : ℝ) : Measurable fun n => spread n t l :=
  ((tilt_meas t l).add (tilt_meas t (-l))).sub ((flat_meas t 0).const_mul 2)

/-- The gain at slope A/(4B) is at least A/4 times the gain at slope 1/B. -/
lemma gain_scaled {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {A x : ℝ} (hA : 4 ≤ A) :
    A / 4 * (g x - g 0) ≤ g (A * x / 4) - g 0 := by
  have hA0 : 0 < A := by linarith
  have h := hg.2 (mem_univ (A * x / 4)) (mem_univ 0) (show 0 ≤ 4 / A by positivity)
    (show 0 ≤ 1 - 4 / A by rw [sub_nonneg, div_le_one hA0]; exact hA) (by ring)
  have e : (4 / A) • (A * x / 4) + (1 - 4 / A) • (0 : ℝ) = x := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  rw [e, smul_eq_mul, smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ A / 4 by positivity)
  have e' : A / 4 * (4 / A * g (A * x / 4) + (1 - 4 / A) * g 0) =
      g (A * x / 4) + (A / 4 - 1) * g 0 := by field_simp
  rw [e'] at h'
  linarith

/-- Two tilted scores in terms of the spread. -/
lemma spread_split {n : Counts} {t : Time} {l v h : ℝ}
    (hh : 2 * h < (tilt n t l - t * v) + (tilt n t (-l) - t * v)) :
    h < spread n t l ∨ h / 2 < |flat n t 0 - t * v| := by
  rcases le_or_gt |flat n t 0 - t * v| (h / 2) with h₁ | h₁
  · left
    have := (abs_le.mp h₁).2
    unfold spread
    linarith
  · exact .inr h₁

theorem spread_prob (hI : Scales.Inputs.{u}) {g : ℝ → ℝ} (hS : Speed.{u} g) {C₀ : ℝ → ℝ}
    (hC₀ : ∀ q, 1 ≤ q → 0 < C₀ q) (hV : AnchorFlatMoments.{u} C₀) {η Q K : ℝ} (hη : 0 < η)
    (hQ0 : 0 < Q) (hK : 1 ≤ K)
    (hQ : ∀ r : Time, 1 ≤ r → ∀ H : ℝ, 1 ≤ H → ∀ l ∈ Ioc (0 : ℝ) 1,
      Scales.Tests.{u} (g 0) η r H l → (r : ℝ) * (g (l / 4) - g 0) ≤ Q * H) :
    ∃ ε A : ℝ, 0 < ε ∧ 4 ≤ A ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ (t : Time) (B : ℝ), 1 ≤ t → A ≤ B →
          (t : ℝ) * (g (1 / B) - g 0) = B → allow P N (g 0) B t ≤ K * B →
          η / 2 ≤ P.real {ω | ε * (A * B) < spread (N ω) t (A / B)} := by
  have hL := hI.1
  have hM := hL.2.2.2.1
  obtain ⟨O, hO, hosc⟩ := flat_osc hC₀ hV hL.2.2.2.2.1 (q := 2) (by norm_num)
  set ε := 1 / (16 * Q) with hε
  have ε0 : 0 < ε := by positivity
  have εQ : Q * (2 * ε) = 1 / 8 := by rw [hε]; field_simp; norm_num
  set S := 2 * K ^ 2 + 2 * O * (2 * ε + 1) with hSd
  have S0 : 0 ≤ S := by positivity
  have K0 : 0 < K := by linarith
  set A := 4 + K / (2 * ε) + (S + 1) / (2 * ε) + 4 * K / (ε * η) with hAd
  have q₁ : 0 ≤ K / (2 * ε) := by positivity
  have q₂ : 0 ≤ (S + 1) / (2 * ε) := by positivity
  have q₃ : 0 ≤ 4 * K / (ε * η) := by positivity
  have A4 : 4 ≤ A := by linarith
  have A0 : 0 < A := by linarith
  have a₁ : K ≤ 2 * ε * A := by
    have : K / (2 * ε) ≤ A := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have a₂ : S + 1 ≤ 2 * ε * A := by
    have : (S + 1) / (2 * ε) ≤ A := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have a₃ : 4 * K ≤ A * (ε * η) := by
    have : 4 * K / (ε * η) ≤ A := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  refine ⟨ε, A, ε0, A4, ?_⟩
  intro Ω _ P _ N h t B ht hAB hroot hall
  by_contra! hlt
  have B4 : 4 ≤ B := A4.trans hAB
  have B0 : 0 < B := by linarith
  have t0 : 0 < t := zero_lt_one.trans_le ht
  set l := A / B with hl
  have l0 : 0 < l := by positivity
  set H := 2 * (ε * (A * B)) with hH
  have H0 : 0 < H := by positivity
  have hKH : K * B ≤ H := by
    have := mul_le_mul_of_nonneg_right a₁ B0.le
    linarith
  have H1 : 1 ≤ H := by nlinarith
  have hfar : P.real {ω | ε * (A * B) / 2 < |flat (N ω) t 0 - t * g 0|} ≤ η / 2 := by
    have hi : Integrable (fun ω => |flat (N ω) t 0 - t * g 0|) P :=
      ((flat_int hM h t).sub (integrable_const _)).abs
    have hx : 0 < ε * (A * B) / 2 := by positivity
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => abs_nonneg (flat (N ω) t 0 - t * g 0)) hi (ε * (A * B) / 2)
    have hf := (first_test hM h (v := g 0) B0.le (le_refl t)).trans hall
    have h₁ : P.real {ω | ε * (A * B) / 2 < |flat (N ω) t 0 - t * g 0|} ≤
        P.real {ω | ε * (A * B) / 2 ≤ |flat (N ω) t 0 - t * g 0|} :=
      measureReal_mono fun ω (hω : _ < _) => hω.le
    refine h₁.trans (le_of_mul_le_mul_left ((hm.trans hf).trans ?_) hx)
    have := mul_le_mul_of_nonneg_right a₃ B0.le
    linarith
  have tests : Scales.Tests.{u} (g 0) η t H l := by
    intro Ω' _ P' _ N' h'
    have hall' : allow P' N' (g 0) B t ≤ K * B := by rwa [allow_same h' h]
    refine ⟨fun p hp => ?_, ?_, ?_⟩
    · have e : (∫ ω, |anchorScore N' p 0 0 ω - (p : ℝ) * g 0| ∂P') =
          ∫ ω, |flat (N' ω) p 0 - p * g 0| ∂P' := integral_congr_ae (by
        filter_upwards [anchor_flat h' p 0] with ω hω
        rw [hω])
      rw [e]
      exact ((first_test hM h' B0.le hp).trans hall').trans hKH
    · have hr : H / l = 2 * ε * B ^ 2 := by
        rw [hH, hl]
        field_simp
      have hr0 : 0 < H / l := by positivity
      have hn : 1 ≤ ⌈H / l⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hr0).ne'
      have hd : (eLpNorm (fun ω => flat (N' ω) t 0 - t * g 0) 2 P').toReal ≤ K * B :=
        ((dev_le hM h' (g 0) B le_rfl).trans (by linarith)).trans hall'
      have hs := second_test h' t hr0.le (dev_mem hM h' (g 0) t) hd
        (hosc Ω' P' N' h' t t0 _ hn 0)
      rw [Real.sqrt_le_left H0.le]
      refine hs.trans ?_
      have hc : (⌈H / l⌉₊ : ℝ) ≤ (2 * ε + 1) * B ^ 2 := by
        have h₁ := Nat.ceil_lt_add_one hr0.le
        rw [hr] at h₁ ⊢
        nlinarith
      have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * O by positivity)
      have h₄ : S ≤ (2 * ε * A) ^ 2 := by nlinarith
      have h₅ := mul_le_mul_of_nonneg_right h₄ (sq_nonneg B)
      have e₁ : H ^ 2 = (2 * ε * A) ^ 2 * B ^ 2 := by rw [hH]; ring
      have e₂ : S * B ^ 2 = 2 * (K * B) ^ 2 + 2 * O * ((2 * ε + 1) * B ^ 2) := by rw [hSd]; ring
      rw [e₁]
      linarith
    · let f : Counts → ℝ := fun n => (tilt n t l - t * g 0) + (tilt n t (-l) - t * g 0)
      have mf : Measurable f :=
        ((tilt_meas t l).sub_const _).add ((tilt_meas t (-l)).sub_const _)
      have e : P'.real {ω | H < (anchorScore N' t l 0 ω - t * g 0) +
            (anchorScore N' t (-l) 0 ω - t * g 0)} = P'.real {ω | H < f (N' ω)} := by
        apply measureReal_congr
        filter_upwards [anchor_tilt h' t l, anchor_tilt h' t (-l)] with ω h₁ h₂
        rw [h₁, h₂]
      have e' : P'.real {ω | H < f (N' ω)} = P.real {ω | H < f (N ω)} :=
        congrArg ENNReal.toReal (((same_clocks h' h).comp mf).measure_mem_eq
          (measurableSet_Ioi (a := H)))
      rw [e, e']
      calc _ ≤ P.real ({ω | ε * (A * B) < spread (N ω) t l} ∪
            {ω | ε * (A * B) / 2 < |flat (N ω) t 0 - t * g 0|}) :=
            measureReal_mono fun ω hω => spread_split hω
        _ ≤ _ := measureReal_union_le _ _
        _ ≤ η := by linarith
  have hq := hQ t ht H H1 l ⟨l0, by rw [hl, div_le_one B0]; exact hAB⟩ tests
  have hg := mul_le_mul_of_nonneg_left (gain_scaled hS.convex (x := 1 / B) A4) t.coe_nonneg
  have e : A * (1 / B) / 4 = l / 4 := by rw [hl]; ring
  rw [e] at hg
  have h₁ : (t : ℝ) * (A / 4 * (g (1 / B) - g 0)) = A / 4 * B := by
    rw [mul_left_comm, hroot]
  have h₂ : Q * H = 1 / 8 * (A * B) := by
    rw [hH, ← εQ]; ring
  have : 0 < A * B := by positivity
  linarith

end TetrominoDeposition.Sh.InverseScale
