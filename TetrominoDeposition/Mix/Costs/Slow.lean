/-
Le Chen. Proof of L:mix-cost: the paths of one window whose velocity is
below the cutoff speed. The duration H is divided into 2^j parts of length ρ, where j is the
first index with |v| ≤ 4 A(ρ)² / ρ. For many parts the band estimate applies, and its error is
a part of the dual cost. For few parts the two one-window bounds do. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.BandProb
public import TetrominoDeposition.Mix.Costs.Parts
import TetrominoDeposition.Mix.Ordinary.Shape
import TetrominoDeposition.Mix.PathCost.Lower
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)
open Shells.Dual (phi)
open Bins (Slopes gainOf gain_neg growth connects_mono)
open Ordinary (scale_grows)

/-- The bounds of one window for the paths below the speed qs. -/
def Slow {S : Type*} [MeasurableSpace S] (X : Diagram S) (s H R z qs ε E : ℝ) (ω : S) : Prop :=
  ∀ (r f : ℝ) (x y : ℤ), InWindow s H R z r f x y → |(x:ℝ) - y| ≤ qs * (f - r) →
    CostsAtLeast X r f x y ((1 - ε) * ((f - r) * phi X.speed (((x:ℝ) - y) / (f - r))) - E) ω ∧
    Connects X r f x y ((1 + ε) * ((f - r) * phi X.speed (((x:ℝ) - y) / (f - r))) + E) ω

section OneDiagram

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ρ A Q P₀ : ℝ}

/-- The dual cost at a velocity of at least 2 A² / ρ is at least A over a duration ρ. -/
lemma phi_large (h : Slopes X ρ A Q P₀) (hA : IsScale X ρ A) {x : ℝ} (hx : |x| ≤ Q)
    (h2 : 2 ≤ |x|) : A ≤ ρ * phi X.speed (x * A ^ 2 / ρ) := by
  have hA0 := h.A_pos
  have g : gainOf X ρ A 1 = 1 := by
    rw [gainOf, hA.2, div_self hA0.ne']
  rcases le_total 0 x with hs | hs
  · rw [abs_of_nonneg hs] at h2
    have := h.le_phi hx 1
    rw [g] at this
    nlinarith
  · rw [abs_of_nonpos hs] at h2
    have := h.le_phi hx (-1)
    rw [gain_neg, g] at this
    nlinarith

variable {ω : S} {s H z w ε B₁ C₁ C₂ C rs : ℝ} {k₁ p : ℕ} {W : ℝ → ℝ}

/-- The events of the window give the bounds. -/
theorem slow_of (hε : 0 < ε) (hε1 : ε < 1) (hrs : 0 < rs) (hrH : rs ≤ H) (hw : 1 ≤ w)
    (hB₁ : 1 < B₁) (hP₀ : 0 ≤ P₀) (hW : ∀ a, rs ≤ a → IsScale X a (W a))
    (sl : ∀ a, rs ≤ a → Slopes X a (W a) 8 P₀)
    (ratio : ∀ a, rs ≤ a → a ≤ H → W H ^ 2 ≤ H / a * W a ^ 2)
    (lower : ∀ (r f : ℝ) (x y : ℤ), InWindow s H (W H ^ 2) z r f x y →
      CostsAtLeast X r f x y (-(C₁ * W H)) ω)
    (upper : ∀ (r f : ℝ) (x y : ℤ), InWindow s H (W H ^ 2) z r f x y →
      |(x:ℝ) - y| ≤ 8 * (B₁ * w ^ k₁) * W H ^ 2 → Connects X r f x y (C₂ * W H) ω)
    (band : ∀ j : ℕ, rs ≤ H / 2 ^ j → B₁ * w ^ k₁ ≤ 2 ^ j →
      Band X s (H / 2 ^ j) (2 ^ j) (W (H / 2 ^ j)) 8 ε z ω)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC : C₁ + 8 * P₀ * (B₁ * w ^ k₁) + C₂ ≤ C) :
    Slow X s H (W H ^ 2) z (W rs ^ 2 / rs) ε (C * W H) ω := by
  intro r f x y hin hv
  obtain ⟨hr, hf, h1, h2, hend⟩ := id hin
  have hH : 0 < H := by linarith
  set h := f - r with hh
  have h0 : 0 < h := by linarith
  let v := ((x:ℝ) - y) / h
  have hvabs : |v| = |(x:ℝ) - y| / h := by rw [abs_div, abs_of_pos h0]
  have hWH : 1 ≤ W H := (hW H hrH).1
  have hp1 (j : ℕ) : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have hT : 1 < B₁ * w ^ k₁ :=
    hB₁.trans_le (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hw))
  -- the number of parts
  have ex : ∃ j : ℕ, rs ≤ H / 2 ^ j ∧ |v| ≤ 4 * (W (H / 2 ^ j) ^ 2 / (H / 2 ^ j)) := by
    obtain ⟨n, n₁, n₂⟩ := exists_nat_pow_near ((one_le_div hrs).2 hrH) (one_lt_two (α := ℝ))
    have k₁ : rs ≤ H / 2 ^ n := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hrs] at n₁
      linarith
    have k₂ : H / 2 ^ n ≤ 2 * rs := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hrs, pow_succ] at n₂
      linarith
    refine ⟨n, k₁, ?_⟩
    have k₃ : W rs ≤ W (H / 2 ^ n) := scale_grows hrs.le k₁ (hW _ le_rfl) (hW _ k₁)
    have k₄ : 0 < W rs := one_pos.trans_le (hW _ le_rfl).1
    have k₅ : |v| ≤ W rs ^ 2 / rs := by rw [hvabs, div_le_iff₀ h0]; exact hv
    refine k₅.trans ?_
    rw [div_le_iff₀ hrs, mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by linarith)]
    have k₆ : W rs ^ 2 ≤ W (H / 2 ^ n) ^ 2 := by gcongr
    calc W rs ^ 2 * (H / 2 ^ n) ≤ W (H / 2 ^ n) ^ 2 * (2 * rs) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ W (H / 2 ^ n) ^ 2 * rs := by positivity
        linarith
  classical
  let j := Nat.find ex
  obtain ⟨j₁, j₂⟩ : rs ≤ H / 2 ^ j ∧ |v| ≤ 4 * (W (H / 2 ^ j) ^ 2 / (H / 2 ^ j)) :=
    Nat.find_spec ex
  set ρ := H / 2 ^ j with hρ
  set A := W ρ with hAdef
  have hρ0 : 0 < ρ := by linarith
  have eH : 2 ^ j * ρ = H := by rw [hρ]; field_simp
  have sj := sl ρ j₁
  have hA0 := sj.A_pos
  have hA2 : 0 < A ^ 2 := by positivity
  have hAW : A ≤ W H := scale_grows hρ0.le
    (by rw [← eH]; exact le_mul_of_one_le_left hρ0.le (hp1 j))
    (hW _ j₁) (hW _ hrH)
  let q := v * ρ / A ^ 2
  have ev : v = q * A ^ 2 / ρ := by
    simp only [q]; rw [div_mul_cancel₀ _ hA2.ne', mul_div_cancel_right₀ _ hρ0.ne']
  have hqabs : |q| = |v| * ρ / A ^ 2 := by
    simp only [q]; rw [abs_div, abs_mul, abs_of_pos hρ0, abs_of_pos hA2]
  have hq : |q| ≤ 4 := by
    rw [hqabs, div_le_iff₀ hA2]
    rw [← mul_div_assoc, le_div_iff₀ hρ0] at j₂
    exact j₂
  have hd : |(x:ℝ) - y| ≤ 8 * 2 ^ j * A ^ 2 := by
    have e : |(x:ℝ) - y| = |v| * h := by rw [hvabs, div_mul_cancel₀ _ h0.ne']
    rw [e]
    calc |v| * h ≤ 4 * (A ^ 2 / ρ) * (2 * H) := by gcongr
      _ = 8 * 2 ^ j * (A ^ 2 / ρ * ρ) := by rw [← eH]; ring
      _ = _ := by rw [div_mul_cancel₀ _ hρ0.ne']
  have hφ := unit_cost sj (x := q) (by linarith)
  rw [← ev] at hφ
  have eφ : h * phi X.speed v = h / ρ * (ρ * phi X.speed v) := by field_simp
  have hφ0 : 0 ≤ h * phi X.speed v := by rw [eφ]; exact mul_nonneg (by positivity) hφ.1
  change CostsAtLeast X r f x y ((1 - ε) * (h * phi X.speed v) - C * W H) ω ∧
    Connects X r f x y ((1 + ε) * (h * phi X.speed v) + C * W H) ω
  rcases lt_or_ge ((2:ℝ) ^ j) (B₁ * w ^ k₁) with few | many
  · -- few parts
    have u₁ : h * phi X.speed v ≤ 8 * P₀ * (B₁ * w ^ k₁) * W H := by
      have a₁ : h / ρ ≤ 2 * (B₁ * w ^ k₁) := by
        rw [div_le_iff₀ hρ0]
        calc h ≤ 2 * (2 ^ j * ρ) := by rw [eH]; exact h2
          _ ≤ 2 * (B₁ * w ^ k₁ * ρ) := by gcongr
          _ = _ := by ring
      have a₂ : ρ * phi X.speed v ≤ P₀ * 4 * W H := hφ.2.trans (by gcongr)
      rw [eφ]
      calc _ ≤ 2 * (B₁ * w ^ k₁) * (P₀ * 4 * W H) := mul_le_mul a₁ a₂ hφ.1 (by positivity)
        _ = _ := by ring
    have u₂ := mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ W H)
    have u₃ : 0 ≤ C₁ * W H := by positivity
    have u₄ : 0 ≤ C₂ * W H := by positivity
    have u₅ : 0 ≤ 8 * P₀ * (B₁ * w ^ k₁) * W H := by positivity
    have u₆ : 0 ≤ ε * (h * phi X.speed v) := by positivity
    constructor
    · refine costs_mono (lower r f x y hin) ?_
      linarith
    · refine connects_mono (upper r f x y hin (hd.trans ?_)) ?_
      · gcongr
      · linarith
  · -- many parts
    have jpos : j ≠ 0 := by
      intro e
      rw [e, pow_zero] at many
      linarith
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero jpos
    have e2 : H / 2 ^ i = 2 * ρ := by
      rw [← eH, hi, pow_succ]; field_simp
    have no := Nat.find_min ex (show i < Nat.find ex by change i < j; omega)
    rw [e2] at no
    have i₁ : rs ≤ 2 * ρ := by linarith
    have i₂ : 4 * (W (2 * ρ) ^ 2 / (2 * ρ)) < |v| := by
      by_contra hn
      exact no ⟨i₁, not_lt.1 hn⟩
    have i₃ : A ≤ W (2 * ρ) := scale_grows hρ0.le (by linarith) (hW _ j₁) (hW _ i₁)
    have hq2 : 2 ≤ |q| := by
      rw [hqabs, le_div_iff₀ hA2]
      have i₄ : 2 * (W (2 * ρ) ^ 2 / ρ) < |v| := by
        have : 4 * (W (2 * ρ) ^ 2 / (2 * ρ)) = 2 * (W (2 * ρ) ^ 2 / ρ) := by field_simp; ring
        rwa [this] at i₂
      rw [← mul_div_assoc, div_lt_iff₀ hρ0] at i₄
      have : A ^ 2 ≤ W (2 * ρ) ^ 2 := by gcongr
      linarith
    have large := phi_large sj (hW _ j₁) (by linarith) hq2
    rw [← ev] at large
    have err : ε * 2 ^ j * A ≤ ε * (h * phi X.speed v) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      rw [eφ]
      refine mul_le_mul ?_ large hA0.le (by positivity)
      rw [le_div_iff₀ hρ0, eH]
      exact h1
    have near : W H ^ 2 ≤ 2 ^ j * A ^ 2 := by
      have := ratio ρ j₁ (by rw [← eH]; exact le_mul_of_one_le_left hρ0.le (hp1 j))
      rwa [show H / ρ = 2 ^ j by rw [← eH]; field_simp] at this
    obtain ⟨b₁, b₂⟩ := band j j₁ many r f x y hr (by rw [eH]; exact hf) (by rw [eH]; exact h1)
      (by rw [eH]; exact h2) hd (hend.imp (fun k => k.trans near) fun k => k.trans near)
    have hC0 : 0 ≤ C * W H := by
      have : 0 ≤ 8 * P₀ * (B₁ * w ^ k₁) := by positivity
      exact mul_nonneg (by linarith) (by linarith)
    exact ⟨costs_mono b₁ (by change _ ≤ h * phi X.speed v - _; linarith),
      connects_mono b₂ (by change h * phi X.speed v + _ ≤ _; linarith)⟩

end OneDiagram

end TetrominoDeposition.Mix.Costs
