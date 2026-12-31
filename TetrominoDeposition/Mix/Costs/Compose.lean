/-
Le Chen. Proof of L:mix-cost: paths joined at a site. A lower bound on a
longer interval of ages, with joins at the two ends, gives one on the shorter interval. Upper
bounds add up. The last part compares h φ(d/h) at two close durations. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Bins.Upper
public import TetrominoDeposition.Mix.CostTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Graphical (Time)
open Ages (Diagram)
open Ordinary (physical_le physical_lt piece_three piece_join between_upper between_lower)
open Shells.Dual (phi)
open Bins (Slopes gainOf)

section OneSample

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S} {a r f b c : ℝ} {x y z : ℤ}
  {K K₁ K₂ K₃ : ℝ}

/-- Joins at the two ends turn a path into one over a longer interval. -/
lemma costs_inside (ha : 0 ≤ a) (har : a ≤ r) (hrf : r < f) (hfb : f ≤ b)
    (h₁ : Connects X f b x x K₁ ω) (h : CostsAtLeast X a b x y K ω)
    (h₃ : Connects X a r y y K₃ ω) : CostsAtLeast X r f x y (K - K₁ - K₃) ω := by
  intro w hw q V hp
  let W : Set Time := Icc (X.physical a) (X.physical b)
  have hW : Between X a b W := ⟨Ioo_subset_Icc_self, Subset.rfl⟩
  have hwW : w ⊆ W := hw.2.trans (Icc_subset_Icc (physical_le X har) (physical_le X hfb))
  have b₁ := between_upper hW hw har hrf.le
  have b₃ := between_lower hW hw hrf.le hfb
  obtain ⟨q₁, V₁, k₁, c₁⟩ := h₁ _ b₁.1 b₁.2
  obtain ⟨q₃, V₃, k₃, c₃⟩ := h₃ _ b₃.1 b₃.2
  obtain ⟨V', k⟩ := piece_three hW hw hwW (ha.trans har) hrf har hfb k₁ hp k₃
  have := h W hW _ V' k
  unfold pathCost at this ⊢
  push_cast at this
  linarith

/-- Two connections in a row. -/
lemma connects_two (hrc : r ≤ c) (hcf : c ≤ f) (h₁ : Connects X c f x z K₁ ω)
    (h₂ : Connects X r c z y K₂ ω) : Connects X r f x y (K₁ + K₂) ω := by
  intro w hl hu
  have hw : Between X r f w := ⟨hl, hu⟩
  have b₁ : Between X c f (w ∩ Ioi (X.physical c)) :=
    ⟨fun v hv => ⟨hl ⟨(physical_le X hrc).trans_lt hv.1, hv.2⟩, hv.1⟩,
      fun v hv => ⟨le_of_lt hv.2, (hu hv.1).2⟩⟩
  have b₂ : Between X r c (w ∩ Iic (X.physical c)) :=
    ⟨fun v hv => ⟨hl ⟨hv.1, hv.2.trans_le (physical_le X hcf)⟩, hv.2.le⟩,
      fun v hv => ⟨(hu hv.1).1, hv.2⟩⟩
  obtain ⟨q₁, V₁, k₁, c₁⟩ := h₁ _ b₁.1 b₁.2
  obtain ⟨q₂, V₂, k₂, c₂⟩ := h₂ _ b₂.1 b₂.2
  obtain ⟨V, k⟩ := piece_join hw b₁ b₂
    (by rw [← inter_union_distrib_left, Iic_union_Ioi, inter_univ])
    (fun v hv u hu => lt_of_le_of_lt hv.2 hu.2) k₁ k₂
  refine ⟨_, V, k, ?_⟩
  push_cast
  linarith

lemma costs_mono (h : CostsAtLeast X r f x y K ω) (hK : K₁ ≤ K) :
    CostsAtLeast X r f x y K₁ ω := fun w hw q V hp => hK.trans (h w hw q V hp)

end OneSample

section Ages

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ρ A Q P₀ : ℝ}

/-- The dual cost at the velocity x A² / ρ, in units of A. -/
lemma unit_cost (h : Slopes X ρ A Q P₀) {x : ℝ} (hx : |x| ≤ Q) :
    0 ≤ ρ * phi X.speed (x * A ^ 2 / ρ) ∧ ρ * phi X.speed (x * A ^ 2 / ρ) ≤ P₀ * |x| * A := by
  refine ⟨h.phi_nonneg hx, ?_⟩
  have h0 : |(0:ℝ)| ≤ Q := by rw [abs_zero]; linarith [h.Q_ge]
  have h1 := h.phi_move hx h0
  have h2 : ρ * phi X.speed (0 * A ^ 2 / ρ) ≤ 0 * A := h.phi_le fun p => by
    rw [mul_zero, zero_sub]
    linarith [h.gain_nonneg p]
  rw [sub_zero] at h1
  linarith

/-- The cost h φ(d/h) at two durations between H/2 and 3 H, where H = M ρ, that differ by at most
η H. -/
lemma age_move (h : Slopes X ρ A Q P₀) {D M η d h₁ h₂ : ℝ} (hM : 0 < M) (hD : 0 ≤ D)
    (hQ : 2 * D ≤ Q) (hd : |d| ≤ D * M * A ^ 2) (l₁ : M * ρ / 2 ≤ h₁) (u₁ : h₁ ≤ 3 * (M * ρ))
    (l₂ : M * ρ / 2 ≤ h₂) (hη : |h₁ - h₂| ≤ η * (M * ρ)) :
    h₁ * phi X.speed (d / h₁) ≤
      h₂ * phi X.speed (d / h₂) + 14 * D * P₀ * η * M * A := by
  have hρ := h.r_pos
  have hA := h.A_pos
  have hP := one_pos.trans_le h.P_ge
  have hH : 0 < M * ρ := mul_pos hM hρ
  have p₁ : 0 < h₁ := by linarith
  have p₂ : 0 < h₂ := by linarith
  have hA2 : 0 < A ^ 2 := by positivity
  let x₁ := d * ρ / (h₁ * A ^ 2)
  let x₂ := d * ρ / (h₂ * A ^ 2)
  have e₁ : d / h₁ = x₁ * A ^ 2 / ρ := by simp only [x₁]; field_simp
  have e₂ : d / h₂ = x₂ * A ^ 2 / ρ := by simp only [x₂]; field_simp
  have bd {h : ℝ} (p : 0 < h) (l : M * ρ / 2 ≤ h) : |d * ρ / (h * A ^ 2)| ≤ 2 * D := by
    rw [abs_div, abs_mul, abs_of_pos hρ, abs_of_pos (mul_pos p hA2), div_le_iff₀ (mul_pos p hA2)]
    calc |d| * ρ ≤ D * M * A ^ 2 * ρ := mul_le_mul_of_nonneg_right hd hρ.le
      _ = 2 * D * (M * ρ / 2 * A ^ 2) := by ring
      _ ≤ 2 * D * (h * A ^ 2) := by gcongr
  have b₁ := bd p₁ l₁
  have b₂ := bd p₂ l₂
  have hx : |x₁ - x₂| ≤ 4 * D * η := by
    have e : x₁ - x₂ = d * ρ / (h₁ * A ^ 2) * ((h₂ - h₁) / h₂) := by
      simp only [x₁, x₂]; field_simp
    rw [e, abs_mul, abs_div (h₂ - h₁), abs_of_pos p₂, abs_sub_comm h₂]
    have h3 : |h₁ - h₂| / h₂ ≤ 2 * η := by
      rw [div_le_iff₀ p₂]
      have : 0 ≤ η := by
        by_contra hn
        have := mul_neg_of_neg_of_pos (not_le.1 hn) hH
        linarith [abs_nonneg (h₁ - h₂)]
      nlinarith
    calc _ ≤ 2 * D * (2 * η) := mul_le_mul b₁ h3 (by positivity) (by positivity)
      _ = _ := by ring
  have k₁ := h.phi_move (b₁.trans hQ) (b₂.trans hQ)
  have k₂ := unit_cost h (b₂.trans hQ)
  rw [e₁, e₂]
  set φ₁ := ρ * phi X.speed (x₁ * A ^ 2 / ρ) with hφ₁
  set φ₂ := ρ * phi X.speed (x₂ * A ^ 2 / ρ) with hφ₂
  have c₁ : h₁ * phi X.speed (x₁ * A ^ 2 / ρ) = h₁ / ρ * φ₁ := by rw [hφ₁]; field_simp
  have c₂ : h₂ * phi X.speed (x₂ * A ^ 2 / ρ) = h₂ / ρ * φ₂ := by rw [hφ₂]; field_simp
  rw [c₁, c₂]
  have v₁ : h₁ / ρ ≤ 3 * M := by rw [div_le_iff₀ hρ]; linarith
  have v₂ : (h₁ - h₂) / ρ ≤ η * M := by
    rw [div_le_iff₀ hρ]
    linarith [le_abs_self (h₁ - h₂)]
  have η0 : 0 ≤ η * M := by
    refine nonneg_of_mul_nonneg_left (b := ρ) ?_ hρ
    linarith [abs_nonneg (h₁ - h₂)]
  have s₁ : h₁ / ρ * φ₁ ≤ h₁ / ρ * φ₂ + 3 * M * (P₀ * (4 * D * η) * A) := by
    have h4 : φ₁ ≤ φ₂ + P₀ * (4 * D * η) * A := k₁.trans (by gcongr)
    have h5 : 0 ≤ P₀ * (4 * D * η) * A := by
      have : 0 ≤ 4 * D * η := (abs_nonneg _).trans hx
      positivity
    calc h₁ / ρ * φ₁ ≤ h₁ / ρ * (φ₂ + P₀ * (4 * D * η) * A) := by gcongr
      _ = h₁ / ρ * φ₂ + h₁ / ρ * (P₀ * (4 * D * η) * A) := by ring
      _ ≤ _ := by gcongr
  have s₂ : h₁ / ρ * φ₂ ≤ h₂ / ρ * φ₂ + η * M * (P₀ * (2 * D) * A) := by
    have h4 : φ₂ ≤ P₀ * (2 * D) * A := k₂.2.trans (by gcongr)
    have e : h₁ / ρ * φ₂ = h₂ / ρ * φ₂ + (h₁ - h₂) / ρ * φ₂ := by ring
    rw [e]
    have h6 : (h₁ - h₂) / ρ * φ₂ ≤ η * M * φ₂ := mul_le_mul_of_nonneg_right v₂ k₂.1
    linarith [mul_le_mul_of_nonneg_left h4 η0]
  linarith

end Ages

end TetrominoDeposition.Mix.Costs
