/-
Le Chen. Proof: E:mix-n-41-1, E:mix-n-41-2 and E:mix-43 from the drop of
the ratio A²/s over one factor J. The drop itself is the hypothesis `UniformDrop` here. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RatioSupplyTarget
public import TetrominoDeposition.Mix.ExcessScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.Saving

open Ages (Diagram)
open Excess

universe v

/-- The first clause of E:mix-n-41-1. -/
def UniformDrop.{w} : Prop :=
  ∃ T J θ : ℝ, 1 ≤ T ∧ 1 < J ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (S : Type w) [MeasurableSpace S] (X : Diagram S) (s A B : ℝ), T ≤ s → IsScale X s A →
      IsScale X (J * s) B → B ^ 2 / (J * s) ≤ θ * (A ^ 2 / s)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {T J θ κ s t A B : ℝ}

/-- The drop over n factors J. -/
lemma drop_iterate (hT : 0 < T) (hJ : 1 < J) (hθ : 0 < θ)
    (hsc : ∀ r : ℝ, T ≤ r → ∃ a, IsScale X r a)
    (hd : ∀ s A B : ℝ, T ≤ s → IsScale X s A → IsScale X (J * s) B →
      B ^ 2 / (J * s) ≤ θ * (A ^ 2 / s))
    (hs : T ≤ s) (hA : IsScale X s A) (n : ℕ) :
    ∀ B : ℝ, IsScale X (J ^ n * s) B → B ^ 2 / (J ^ n * s) ≤ θ ^ n * (A ^ 2 / s) := by
  have hs0 : 0 < s := hT.trans_le hs
  induction n with
  | zero =>
    intro B hB
    rw [pow_zero, one_mul] at hB
    rw [pow_zero, pow_zero, one_mul, one_mul]
    exact ratio_anti hA hB (scale_mono hA hB le_rfl)
  | succ n ih =>
    intro B hB
    have hr : T ≤ J ^ n * s :=
      hs.trans (le_mul_of_one_le_left hs0.le (one_le_pow₀ hJ.le))
    have he : J ^ (n+1) * s = J * (J ^ n * s) := by ring
    obtain ⟨b, hb⟩ := hsc _ hr
    rw [he] at hB ⊢
    calc _ ≤ θ * (b ^ 2 / (J ^ n * s)) := hd _ _ _ hr hb hB
      _ ≤ θ * (θ ^ n * (A ^ 2 / s)) := mul_le_mul_of_nonneg_left (ih b hb) hθ.le
      _ = _ := by ring

/-- The square of the ratio of two scales, with the saving κ. -/
lemma square_saving (hT : 0 < T) (hJ : 1 < J) (hθ : 0 < θ) (hκ : 0 < κ)
    (hθJ : θ ≤ J ^ (-(2 * κ))) (hsc : ∀ r : ℝ, T ≤ r → ∃ a, IsScale X r a)
    (hd : ∀ s A B : ℝ, T ≤ s → IsScale X s A → IsScale X (J * s) B →
      B ^ 2 / (J * s) ≤ θ * (A ^ 2 / s))
    (hs : T ≤ s) (hst : s ≤ t) (hA : IsScale X s A) (hB : IsScale X t B) :
    (B / A) ^ 2 ≤ θ⁻¹ * (t / s) ^ (1 - 2 * κ) := by
  have hs0 : 0 < s := hT.trans_le hs
  have ht0 : 0 < t := hs0.trans_le hst
  have hA0 := scale_pos hA
  have hJ0 : 0 < J := by linarith
  have hx : 0 < t / s := by positivity
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hs0).2 hst) hJ
  have hnt : J ^ n * s ≤ t := (le_div_iff₀ hs0).1 hn
  obtain ⟨b, hb⟩ := hsc _ (hs.trans (le_mul_of_one_le_left hs0.le (one_le_pow₀ hJ.le)))
  have h₁ : B ^ 2 / t ≤ θ ^ n * (A ^ 2 / s) :=
    (ratio_anti hb hB (scale_mono hb hB hnt)).trans (drop_iterate hT hJ hθ hsc hd hs hA n b hb)
  have h₂ : θ ^ (n+1) ≤ (t / s) ^ (-(2 * κ)) := by
    calc θ ^ (n+1) ≤ (J ^ (-(2 * κ))) ^ (n+1) := pow_le_pow_left₀ hθ.le hθJ _
      _ = (J ^ (n+1)) ^ (-(2 * κ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, mul_comm, Real.rpow_mul hJ0.le,
          Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hx hn'.le (by linarith)
  have h₃ : θ ^ n = θ⁻¹ * θ ^ (n+1) := by rw [pow_succ]; field_simp
  have h₄ : (t / s) ^ (1 - 2 * κ) = t / s * (t / s) ^ (-(2 * κ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
  have h₅ : (B / A) ^ 2 = B ^ 2 / t * (t / A ^ 2) := by field_simp
  rw [h₅, h₄]
  calc B ^ 2 / t * (t / A ^ 2) ≤ θ ^ n * (A ^ 2 / s) * (t / A ^ 2) := by gcongr
    _ = θ⁻¹ * (t / s * θ ^ (n+1)) := by rw [h₃]; field_simp
    _ ≤ _ := by gcongr

/-- E:mix-n-41-2 from the square at the scales 1/H and 1/h. -/
lemma gain_saving {h H : ℝ} (hT : 1 ≤ T) (hθ : 0 < θ) (hκ : 0 < κ) (hκ' : κ ≤ 1/8)
    (hroot : ∀ a, IsScale X T a → a ≤ Real.sqrt T) (hsc : ∃ a, IsScale X T a)
    (hsq : ∀ s t A B : ℝ, T ≤ s → s ≤ t → IsScale X s A → IsScale X t B →
      (B / A) ^ 2 ≤ θ⁻¹ * (t / s) ^ (1 - 2 * κ))
    (hh : 0 < h) (hhH : h ≤ H) (hH : H ≤ T ^ (-(1/2) : ℝ)) :
    X.speed h - X.speed 0 ≤ θ ^ (-(1 / (1 - 2 * κ))) *
      (h / H) ^ (1 + 4 * κ / (1 - 2 * κ)) * (X.speed H - X.speed 0) := by
  have hT0 : 0 < T := by linarith
  have hH0 := hh.trans_le hhH
  have hK := gainAt_pos X hh
  have hK' := gainAt_pos X hH0
  have hw : 0 < 1 - 2 * κ := by linarith
  have hTH : Real.sqrt T ≤ 1 / H := by
    rw [le_one_div (Real.sqrt_pos.2 hT0) hH0, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hT0.le]
    exact hH
  have hH1 : 1 ≤ 1 / H := (Real.one_le_sqrt.2 hT).trans hTH
  have hhH' : 1 / H ≤ 1 / h := one_div_le_one_div_of_le hh hhH
  obtain ⟨s, hs⟩ := scale_exists (X := X) hH1
  obtain ⟨t, ht⟩ := scale_exists (X := X) (hH1.trans hhH')
  obtain ⟨a, ha⟩ := hsc
  have hTs : T ≤ s := age_mono ha hs ((hroot a ha).trans hTH)
  have h₁ := hsq s t _ _ hTs (age_mono hs ht hhH') hs ht
  have hs' : s = 1 / H / gainAt X H := by
    rw [eq_div_iff hK'.ne']
    simpa only [one_div_one_div] using scale_gain hs
  have ht' : t = 1 / h / gainAt X h := by
    rw [eq_div_iff hK.ne']
    simpa only [one_div_one_div] using scale_gain ht
  let R := h / H
  let Q := gainAt X h / gainAt X H
  have hR : 0 < R := div_pos hh hH0
  have hQ : 0 < Q := div_pos hK hK'
  have e₁ : 1 / h / (1 / H) = R⁻¹ := by unfold R; field_simp
  have e₂ : t / s = (R * Q)⁻¹ := by rw [hs', ht']; unfold R Q; field_simp
  rw [e₁, e₂, Real.inv_rpow (by positivity), Real.mul_rpow hR.le hQ.le] at h₁
  have h₂ : Q ^ (1 - 2 * κ) ≤ θ⁻¹ * R ^ (1 + 2 * κ) := by
    have e₃ : R ^ (1 + 2 * κ) * R ^ (1 - 2 * κ) = R ^ 2 := by
      rw [← Real.rpow_add hR, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have hp := Real.rpow_pos_of_pos hR (1 - 2 * κ)
    have hq := Real.rpow_pos_of_pos hQ (1 - 2 * κ)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity)] at h₁
    refine le_of_mul_le_mul_right ?_ hp
    calc _ = R ^ (1 - 2 * κ) * Q ^ (1 - 2 * κ) := mul_comm _ _
      _ ≤ R ^ 2 * θ⁻¹ := h₁
      _ = _ := by rw [← e₃]; ring
  have h₃ : Q ≤ θ ^ (-(1 / (1 - 2 * κ))) * R ^ (1 + 4 * κ / (1 - 2 * κ)) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hQ.le _) h₂ (one_div_pos.2 hw).le
    rw [← Real.rpow_mul hQ.le, mul_one_div_cancel hw.ne', Real.rpow_one,
      Real.mul_rpow (inv_nonneg.2 hθ.le) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
      Real.inv_rpow hθ.le, ← Real.rpow_neg hθ.le] at this
    have e : (1 + 2 * κ) * (1 / (1 - 2 * κ)) = 1 + 4 * κ / (1 - 2 * κ) := by field_simp; ring
    rwa [e] at this
  exact (div_le_iff₀ hK').1 h₃

end OneDiagram

/-- The rest of L:mix-n-41 and E:mix-43 from the drop. -/
theorem saving_of_drop (hscale : UniformScale.{v}) (hdev : UniformDeviation.{v})
    (hratio : UniformScaleRatio.{v}) (hdrop : UniformDrop.{v}) :
    UniformPowerSaving.{v} ∧ UniformPowerRatio.{v} := by
  obtain ⟨_, _, s₀, _, _, hs₀, hscale⟩ := hscale
  obtain ⟨c, D, s₁, hc, hD, hs₁, hdev⟩ := hdev
  obtain ⟨a, s₂, ha, hs₂, hratio⟩ := hratio
  obtain ⟨T₁, J, θ, hT₁, hJ, hθ, hθ1, hdrop⟩ := hdrop
  have hlJ : 0 < Real.log J := Real.log_pos hJ
  have hlθ : Real.log θ < 0 := Real.log_neg hθ hθ1
  obtain ⟨κ, hκ, hκ8, hκJ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/8 ∧ κ * (2 * Real.log J) ≤ -Real.log θ :=
    ⟨min (1/8) (-Real.log θ / (2 * Real.log J)),
      lt_min (by norm_num) (div_pos (by linarith) (by positivity)), min_le_left _ _,
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  have hθJ : θ ≤ J ^ (-(2 * κ)) := by
    have hJ0 : 0 < J := by linarith
    refine (Real.log_le_log_iff hθ (Real.rpow_pos_of_pos hJ0 _)).1 ?_
    rw [Real.log_rpow hJ0]
    linarith
  obtain ⟨T, hT, h₀, h₁, h₂⟩ : ∃ T : ℝ, T₁ ≤ T ∧ s₀ ≤ T ∧ s₁ ≤ T ∧ s₂ ≤ T :=
    ⟨max (max T₁ s₀) (max s₁ s₂), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hT1 : 1 ≤ T := hT₁.trans hT
  have hT0 : 0 < T := by linarith
  have hsc (S : Type v) [MeasurableSpace S] (X : Diagram S) (r : ℝ) (hr : T ≤ r) :
      ∃ a, IsScale X r a := (hscale S X r (h₀.trans hr)).1.exists
  have hsq (S : Type v) [MeasurableSpace S] (X : Diagram S) (s t A B : ℝ) (hs : T ≤ s)
      (hst : s ≤ t) (hA : IsScale X s A) (hB : IsScale X t B) :
      (B / A) ^ 2 ≤ θ⁻¹ * (t / s) ^ (1 - 2 * κ) :=
    square_saving hT0 hJ hθ hκ hθJ (hsc S X)
      (fun s A B hs => hdrop S X s A B (hT.trans hs)) hs hst hA hB
  have hroot (S : Type v) [MeasurableSpace S] (X : Diagram S) (s t A B : ℝ) (hs : T ≤ s)
      (hst : s ≤ t) (hA : IsScale X s A) (hB : IsScale X t B) :
      B / A ≤ θ ^ (-(1/2) : ℝ) * (t / s) ^ (1/2 - κ) := by
    have hs0 : 0 < s := hT0.trans_le hs
    have hx : 0 < t / s := div_pos (hs0.trans_le hst) hs0
    refine le_of_sq_le_sq ((hsq S X s t A B hs hst hA hB).trans_eq ?_) (by positivity)
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le,
      ← Real.rpow_mul hx.le, ← Real.rpow_neg_one]
    congr 2 <;> push_cast <;> ring
  refine ⟨⟨T, J, θ, κ, D ^ 2 / c ^ 2, hT1, hJ, hθ, hθ1, hκ, hκ8, by positivity, ?_⟩, ?_⟩
  · intro S _ X
    refine ⟨fun s A B hs => hdrop S X s A B (hT.trans hs), hroot S X, ?_, ?_⟩
    · intro s t hs hst
      obtain ⟨A, hA⟩ := hsc S X s hs
      obtain ⟨B, hB⟩ := hsc S X t (hs.trans hst)
      have hA0 := scale_pos hA
      have hB0 := scale_pos hB
      obtain ⟨-, l₁, l₂, -⟩ := hdev S X s A (h₁.trans hs) hA
      obtain ⟨hm, -, -, l₃⟩ := hdev S X t B (h₁.trans (hs.trans hst)) hB
      refine ⟨hm, ?_⟩
      have h₃ : (c * A) ^ 2 ≤ variance (X.score 0 s 0 0) X.law :=
        (Real.le_sqrt (by positivity) (variance_nonneg _ _)).1 (l₁.trans l₂)
      have h₄ : variance (X.score 0 t 0 0) X.law ≤ (D * B) ^ 2 :=
        (Real.sqrt_le_left (by positivity)).1 l₃
      calc _ ≤ (D * B) ^ 2 := h₄
        _ = D ^ 2 / c ^ 2 * (B / A) ^ 2 * (c * A) ^ 2 := by field_simp
        _ ≤ D ^ 2 / c ^ 2 * (θ⁻¹ * (t / s) ^ (1 - 2 * κ)) *
            variance (X.score 0 s 0 0) X.law := by
          have hx : 0 ≤ t / s := div_nonneg (by linarith) (by linarith)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hsq S X s t A B hs hst hA hB)
            (by positivity)) h₃ (by positivity) (by positivity)
        _ = _ := by ring
    · intro h H hh hhH hH
      exact gain_saving hT1 hθ hκ hκ8 (fun a ha => ((hscale S X T h₀).2 a ha).2)
        (hsc S X T le_rfl) (hsq S X) hh hhH hH
  · refine ⟨min (1/4) a, 1/2 - κ, max 2 (θ ^ (-(1/2) : ℝ)), T, lt_min (by norm_num) ha,
      (min_le_left _ _).trans_lt (by linarith), by linarith,
      le_trans (by norm_num) (le_max_left _ _), hT1, ?_⟩
    intro S _ X r t A B hr hrt hA hB
    have hr0 : 0 < r := hT0.trans_le hr
    have hx : 1 ≤ t / r := (one_le_div hr0).2 hrt
    have hx0 : 0 < t / r := by linarith
    obtain ⟨l₁, l₂⟩ := hratio S X r t A B (h₂.trans hr) hrt hA hB
    refine ⟨le_trans ?_ l₁, (hroot S X r t A B hr hrt hA hB).trans ?_, l₂⟩
    · exact div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hx (min_le_right _ _))
        two_pos (le_max_left _ _)
    · gcongr
      exact le_max_right _ _

end TetrominoDeposition.Mix.Saving
