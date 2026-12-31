/-
Le Chen. T:sh-order. Score comparisons for a changed slab. Book, Chapter 20. The path
decompositions, connections and exclusion tests are inputs.
-/
module

public import TetrominoDeposition.Sh.AnchorContactsTarget
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Contacts

variable {b ℓ v ε w h M S P Q T q : ℝ}

/-- A boundary path starts within `loss` of the old maximum. Its return
replaces a typical old segment and pays the spatial cost of rejoining.
For loss C₈ h, the budget follows from A ≥ 10⁴ (C₈ + 1) and A h ≤ b ℓ. -/
lemma slab_return_gain {loss R U : ℝ} (hbl : 0 ≤ b * ℓ)
    (hbudget : 10^4 * (loss + h) ≤ b * ℓ)
    (hold : M ≤ P + Q + T + loss) (htyp : Q ≤ (v + b / 10^5) * ℓ)
    (hreturn : (v + b) * ℓ ≤ R) (hjoin : T ≤ U + (b / 10^5 * ℓ + h))
    (hnew : P + R + U ≤ S) :
    M + 0.999 * b * ℓ ≤ S := by
  linarith only [hbl, hbudget, hold, htyp, hreturn, hjoin, hnew]

/-- The long connection and short wait each cost at most one thousandth
of the gain. The two estimates use the same duration cutoff ε ℓ. -/
lemma slab_error_bounds (hb : 0 ≤ b) (hℓ : 0 ≤ ℓ) (hv : 0 ≤ v)
    (hε : ε = b / 10^5 / (1 + v)) (hw : w + 1 ≤ h) (hscale : 10^4 * h ≤ b * ℓ) :
    ε * ℓ ≤ 0.001 * b * ℓ ∧
      v * (ε * ℓ) + (2 * w + 2 + h) ≤ 0.001 * b * ℓ := by
  have hd : 0 < 1 + v := by linarith only [hv]
  have he : 0 ≤ ε := by
    rw [hε]
    exact div_nonneg (div_nonneg hb (by norm_num)) hd.le
  have hsum : ε * (1 + v) * ℓ = b / 10^5 * ℓ :=
    congrArg (fun z : ℝ => z * ℓ) ((eq_div_iff hd.ne').mp hε)
  have hεℓ := mul_nonneg he hℓ
  constructor
  · linarith only [hsum, mul_nonneg hv hεℓ, mul_nonneg hb hℓ]
  · linarith only [hsum, hεℓ, hw, hscale, mul_nonneg hb hℓ]

/-- Spatial comparison after waiting. Either endpoint may be one step
outside the replacement band. -/
lemma slab_endpoint_cost {i x y U : ℝ} (hx : |x - i| ≤ w + 1)
    (hy : |y - i| ≤ w + 1) (hspatial : |T - U| ≤ |y - x| + h) :
    T ≤ U + (2 * w + 2 + h) := by
  have hxy := abs_sub_le y i x
  rw [abs_sub_comm i x] at hxy
  linarith only [hx, hy, hxy, (abs_le.mp hspatial).2]

/-- Compare a new path of score S with an old optimum M. P and T are
the unaffected prefix and suffix scores. The changed portion earns Q
in time q. At equality in the duration test use the old connection. -/
lemma slab_comparison (hv : 0 ≤ v)
    (herr : ε * ℓ ≤ 0.001 * b * ℓ ∧
      v * (ε * ℓ) + (2 * w + 2 + h) ≤ 0.001 * b * ℓ)
    (hnew : S ≤ P + Q + T)
    (hlong : ε * ℓ ≤ q → ∃ R : ℝ, v * q - ε * ℓ ≤ R ∧ P + R + T ≤ M)
    (hshort : q < ε * ℓ → ∃ U : ℝ, T ≤ U + (2 * w + 2 + h) ∧ P + U ≤ M) :
    S ≤ M + (Q - v * q + 0.001 * b * ℓ) := by
  rcases le_or_gt (ε * ℓ) q with hq | hq
  · obtain ⟨R, hR, hold⟩ := hlong hq
    linarith only [hnew, hR, hold, herr.1]
  · obtain ⟨U, hU, hold⟩ := hshort hq
    linarith only [hnew, hU, hold, herr.2, mul_le_mul_of_nonneg_left hq.le hv]

/-- The single exclusion uses a weak lower cutoff, so the resulting
upper bound is strict for paths with a changed portion. -/
lemma slab_single_exclusion (hcmp : S ≤ M + (Q - v * q + 0.001 * b * ℓ))
    (hexcl : ¬ v * q + 3 * b * ℓ ≤ Q) :
    S < M + 3.001 * b * ℓ := by
  linarith only [hcmp, lt_of_not_ge hexcl]

/-- Required rewards before and after the possible loss from rounding
the marking tolerance up to an integer. -/
lemma slab_thresholds (hcmp : S ≤ M + (Q - v * q + 0.001 * b * ℓ)) :
    (M + 0.999 * b * ℓ ≤ S → v * q + 0.998 * b * ℓ ≤ Q) ∧
    (M + 0.998 * b * ℓ ≤ S → v * q + 0.997 * b * ℓ ≤ Q) := by
  constructor <;> intro hs <;> linarith only [hcmp, hs]

/-- Two paths meeting even the rounded threshold must share a launch.
The tested subintervals can have different durations, and their launch
sets U₁, U₂ need only be subsets of the respective prefix launch sets. -/
lemma slab_double_exclusion {α : Type*} {U₁ U₂ A₁ A₂ : Finset α}
    {q₁ q₂ Q₁ Q₂ S₁ S₂ : ℝ} (hbl : 0 ≤ b * ℓ)
    (hc₁ : S₁ ≤ M + (Q₁ - v * q₁ + 0.001 * b * ℓ))
    (hc₂ : S₂ ≤ M + (Q₂ - v * q₂ + 0.001 * b * ℓ))
    (hs₁ : M + 0.998 * b * ℓ ≤ S₁) (hs₂ : M + 0.998 * b * ℓ ≤ S₂)
    (hu₁ : U₁ ⊆ A₁) (hu₂ : U₂ ⊆ A₂)
    (hexcl : Disjoint U₁ U₂ → v * q₁ + 0.995 * b * ℓ ≤ Q₁ →
      v * q₂ + 0.995 * b * ℓ ≤ Q₂ → False) :
    ¬ Disjoint A₁ A₂ := by
  intro hd
  apply hexcl (Finset.disjoint_of_subset_left hu₁ (Finset.disjoint_of_subset_right hu₂ hd))
  · linarith only [hbl, (slab_thresholds hc₁).2 hs₁]
  · linarith only [hbl, (slab_thresholds hc₂).2 hs₂]

/-- Uniform continuation estimate (E:sh-contacts-9). Only improvements
need a changed portion. The other direction uses the cost of waiting
from the first affected old ring. -/
lemma slab_continuation_bound {ι : Type*} {φ φ' : ι → ℝ} {C : ℝ}
    (hb : b ≤ 1) (hℓ : 0 ≤ ℓ) (hh : h ≤ ℓ) (hC : 0 ≤ C)
    (hrise : ∀ i, φ i < φ' i → ∃ q Q : ℝ,
      φ' i ≤ φ i + (Q - v * q + 0.001 * b * ℓ) ∧ ¬ v * q + 3 * b * ℓ ≤ Q)
    (hwait : ∀ i, φ i ≤ φ' i + C * (ℓ + h)) :
    ∀ i, |φ' i - φ i| ≤ max (2 * C) 3.001 * ℓ := by
  intro i
  apply abs_le.mpr
  constructor
  · have hlo := mul_le_mul_of_nonneg_right (le_max_left (2 * C) 3.001) hℓ
    linarith only [hwait i, hlo, mul_le_mul_of_nonneg_left hh hC]
  · have hhi := mul_le_mul_of_nonneg_right (le_max_right (2 * C) 3.001) hℓ
    rcases le_or_gt (φ' i) (φ i) with hi | hi
    · linarith only [hi, hhi, hℓ]
    · obtain ⟨q, Q, hc, he⟩ := hrise i hi
      linarith only [slab_single_exclusion hc he, hhi, mul_le_mul_of_nonneg_right hb hℓ]

end TetrominoDeposition.Sh.Contacts
