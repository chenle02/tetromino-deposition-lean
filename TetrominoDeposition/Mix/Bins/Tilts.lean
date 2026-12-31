/-
Le Chen. Slopes on the scale 1/A for L:mix-bins. The gain K_r(p) = r K(p/A) / A grows faster
than any line from a radius P₀ on, which is chosen before the diagram. Hence a finite grid of
slopes serves all velocities of the order A² / r, and φ is Lipschitz there. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathCost.Scale

@[expose] public section

open Set

noncomputable section

namespace TetrominoDeposition.Mix.Bins

open Ages (Diagram)
open Shells.Dual (Standing phi values)
open Shells.Variables (Scales kappa)

universe v

variable {S : Type v} [MeasurableSpace S]

/-- The gain at the slope p / A over the age r, in units of A. -/
def gainOf (X : Diagram S) (r A p : ℝ) : ℝ := r * (X.speed (p / A) - X.speed 0) / A

variable {X : Diagram S} {r A : ℝ}

lemma gain_zero : gainOf X r A 0 = 0 := by simp [gainOf]

lemma gain_neg (p : ℝ) : gainOf X r A (-p) = gainOf X r A p := by
  rw [gainOf, neg_div, Speed.speed_even X, gainOf]

/-- The tilted value of a velocity x A² / r. -/
lemma tilt_value (hr : 0 < r) (hA : 0 < A) (p x : ℝ) :
    (p * x - gainOf X r A p) * A =
      r * (p / A * (x * A ^ 2 / r) - kappa X.speed (p / A)) := by
  unfold gainOf kappa
  field_simp

/-- The facts on the gain at one age: it is even, grows with |p| at least linearly along rays, and
exceeds Q |p| from the radius P₀ on. -/
structure Slopes (X : Diagram S) (r A Q P₀ : ℝ) : Prop where
  r_pos : 0 < r
  A_ge : 1 ≤ A
  Q_ge : 1 ≤ Q
  P_ge : 1 ≤ P₀
  ray : ∀ s p : ℝ, 0 < s → s ≤ 1 → gainOf X r A (s * p) ≤ s * gainOf X r A p
  mono : ∀ p p' : ℝ, |p| ≤ |p'| → gainOf X r A p ≤ gainOf X r A p'
  grow : Q * P₀ ≤ gainOf X r A P₀

/-- The radius of the slopes. -/
theorem growth (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ P₀ r₀ : ℝ, 1 ≤ P₀ ∧ 1 ≤ r₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ),
      r₀ ≤ r → IsScale X r A → Slopes X r A Q P₀ := by
  obtain ⟨t₀, a, b, R, ht₀, ha, hab, hb, hR, H⟩ := PathCost.standing HS HP
  have h₂ : 0 < 1 - 2 * b := by linarith
  have hQR : 1 ≤ Q * R ^ 2 := by nlinarith
  let m := (Q * R ^ 2) ^ (1 - 2 * b)⁻¹
  have hm : 1 ≤ m := Real.one_le_rpow hQR (inv_nonneg.mpr h₂.le)
  have hm₀ : 0 < m := by linarith
  have he : m ^ (1 - 2 * b) = Q * R ^ 2 := Real.rpow_inv_rpow (by positivity) h₂.ne'
  have hmb : 1 ≤ m ^ b := Real.one_le_rpow hm (ha.trans hab).le
  refine ⟨R * m ^ b, t₀ * m, by nlinarith, by nlinarith, fun S _ X r A hr hA => ?_⟩
  have ht : 0 < t₀ := by linarith
  have hr₀ : 0 < r := (mul_pos ht hm₀).trans_le hr
  have hA0 : 0 < A := one_pos.trans_le hA.1
  have hB : (PathCost.ages X t₀ a b R).B r = A := PathCost.scale_eq hr₀ hA
  have hk := (H S X).kappa_lower (r := r) (m := m) ((le_div_iff₀ hm₀).mpr hr) hm
  change _ ≤ kappa X.speed (R * m ^ b / (PathCost.ages X t₀ a b R).B r) at hk
  change (PathCost.ages X t₀ a b R).B r / (R * m ^ b) * m / r ≤ _ at hk
  rw [hB] at hk
  have hP : 0 < R * m ^ b := by positivity
  have hs : m = m ^ b * m ^ b * (Q * R ^ 2) := by
    rw [← he, ← Real.rpow_add hm₀, ← Real.rpow_add hm₀]
    ring_nf
    rw [Real.rpow_one]
  refine ⟨hr₀, hA.1, hQ, by nlinarith, fun s p h1 h2 => ?_, fun p p' h => ?_, ?_⟩
  · have h := (H S X).kappa_mul_le h1.le h2 (p / A)
    rw [← mul_div_assoc] at h
    have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hr₀.le) hA0.le
    refine h'.trans (le_of_eq ?_)
    unfold gainOf kappa
    ring
  · have h := (H S X).kappa_abs_le (p := p / A) (p' := p' / A) (by
      rw [abs_div, abs_div]
      exact div_le_div_of_nonneg_right h (abs_nonneg A))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hr₀.le) hA0.le
  unfold gainOf
  rw [le_div_iff₀ hA0]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hk hr₀.le)
  rw [show r * (A / (R * m ^ b) * m / r) = A * m / (R * m ^ b) by field_simp,
    eq_div_iff hP.ne']
  linear_combination (-A) * hs

namespace Slopes

variable {Q P₀ : ℝ} (h : Slopes X r A Q P₀)

include h

lemma A_pos : 0 < A := one_pos.trans_le h.A_ge

lemma gain_nonneg (p : ℝ) : 0 ≤ gainOf X r A p := by
  rw [← gain_zero (X := X) (r := r) (A := A)]
  exact h.mono _ _ (by simp)

/-- Slopes beyond the radius are worse than the slope 0. -/
lemma cap {p x : ℝ} (hx : |x| ≤ Q) (hp : P₀ ≤ |p|) : p * x - gainOf X r A p ≤ 0 := by
  have hP := one_pos.trans_le h.P_ge
  have hp0 : 0 < |p| := hP.trans_le hp
  have h1 := h.ray (P₀ / |p|) |p| (by positivity) ((div_le_one hp0).2 hp)
  rw [div_mul_cancel₀ _ hp0.ne'] at h1
  have h2 := h.mono |p| p (by rw [abs_abs])
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ P₀ / |p|)
  have h4 : Q * P₀ ≤ P₀ / |p| * gainOf X r A p := h.grow.trans (h1.trans h3)
  have h5 : Q * |p| ≤ gainOf X r A p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp0] at h4
    refine le_of_mul_le_mul_left ?_ hP
    linarith
  have h6 : p * x ≤ |p| * Q := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx hp0.le
  linarith

/-- A slope can be moved to the grid of step δ, whose largest point is the radius. -/
lemma round {δ : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : n * δ = P₀) {x : ℝ} (hx : |x| ≤ Q) (p : ℝ) :
    ∃ k : ℤ, |k| ≤ n ∧
      p * x - gainOf X r A p ≤ k * δ * x - gainOf X r A (k * δ) + δ * Q := by
  have hQ : 0 ≤ Q := zero_le_one.trans h.Q_ge
  rcases le_or_gt P₀ |p| with hp | hp
  · refine ⟨0, by simp, (h.cap hx hp).trans ?_⟩
    rw [Int.cast_zero, zero_mul, zero_mul, gain_zero]
    have := mul_nonneg hδ.le hQ
    linarith
  · let k := ⌊|p| / δ⌋₊
    have hk₁ : (k:ℝ) * δ ≤ |p| := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
    have hk₂ : |p| < (k + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
    have hkn : k ≤ n := by
      have h1 : (k:ℝ) * δ < n * δ := by rw [hn]; exact hk₁.trans_lt hp
      exact_mod_cast (lt_of_mul_lt_mul_right h1 hδ.le).le
    have hk₀ : 0 ≤ (k:ℝ) * δ := by positivity
    have close : ∀ p', |p - p'| ≤ δ → |p'| ≤ |p| →
        p * x - gainOf X r A p ≤ p' * x - gainOf X r A p' + δ * Q := by
      intro p' h₁ h₂
      have h₃ : (p - p') * x ≤ δ * Q := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul h₁ hx (abs_nonneg x) hδ.le)
      have := h.mono p' p h₂
      linarith
    rcases le_total 0 p with hs | hs
    · rw [abs_of_nonneg hs] at hk₁ hk₂
      refine ⟨k, by simpa using hkn, ?_⟩
      rw [Int.cast_natCast]
      refine close _ ?_ ?_
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rwa [abs_of_nonneg hk₀, abs_of_nonneg hs]
    · rw [abs_of_nonpos hs] at hk₁ hk₂
      refine ⟨-k, by simpa using hkn, ?_⟩
      rw [Int.cast_neg, Int.cast_natCast, neg_mul]
      refine close _ ?_ ?_
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rwa [abs_neg, abs_of_nonneg hk₀, abs_of_nonpos hs]

lemma values_le {x B : ℝ} (hB : ∀ p : ℝ, p * x - gainOf X r A p ≤ B) :
    B * A / r ∈ upperBounds (values X.speed (x * A ^ 2 / r)) := by
  rintro _ ⟨s, rfl⟩
  have h1 := tilt_value (X := X) h.r_pos h.A_pos (s * A) x
  rw [mul_div_cancel_right₀ _ h.A_pos.ne'] at h1
  rw [le_div_iff₀ h.r_pos, mul_comm _ r, ← h1]
  exact mul_le_mul_of_nonneg_right (hB _) h.A_pos.le

/-- φ is finite at the velocities of the order A² / r. -/
lemma bdd {x : ℝ} (hx : |x| ≤ Q) : BddAbove (values X.speed (x * A ^ 2 / r)) := by
  have hP := one_pos.trans_le h.P_ge
  refine ⟨_, h.values_le (B := P₀ * Q) fun p => ?_⟩
  have hQ : 0 ≤ Q := zero_le_one.trans h.Q_ge
  rcases le_or_gt P₀ |p| with hp | hp
  · exact (h.cap hx hp).trans (by positivity)
  · have h1 : p * x ≤ P₀ * Q := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul hp.le hx (abs_nonneg x) hP.le
    linarith [h.gain_nonneg p]

/-- φ is a supremum, in units of A. -/
lemma phi_le {x B : ℝ} (hB : ∀ p : ℝ, p * x - gainOf X r A p ≤ B) :
    r * phi X.speed (x * A ^ 2 / r) ≤ B * A := by
  have h1 := csSup_le (range_nonempty _) (h.values_le hB)
  have h2 := mul_le_mul_of_nonneg_left h1 h.r_pos.le
  rwa [mul_div_cancel₀ _ h.r_pos.ne'] at h2

lemma le_phi {x : ℝ} (hx : |x| ≤ Q) (p : ℝ) :
    (p * x - gainOf X r A p) * A ≤ r * phi X.speed (x * A ^ 2 / r) := by
  rw [tilt_value h.r_pos h.A_pos]
  exact mul_le_mul_of_nonneg_left (le_csSup (h.bdd hx) ⟨p / A, rfl⟩) h.r_pos.le

lemma phi_nonneg {x : ℝ} (hx : |x| ≤ Q) : 0 ≤ r * phi X.speed (x * A ^ 2 / r) := by
  have := h.le_phi hx 0
  rwa [gain_zero, zero_mul, sub_zero, zero_mul] at this

/-- φ is Lipschitz at these velocities. -/
lemma phi_move {x x' : ℝ} (hx : |x| ≤ Q) (hx' : |x'| ≤ Q) :
    r * phi X.speed (x * A ^ 2 / r) ≤
      r * phi X.speed (x' * A ^ 2 / r) + P₀ * |x - x'| * A := by
  have hA := h.A_pos
  have hP := one_pos.trans_le h.P_ge
  have h0 := h.phi_nonneg hx'
  refine (h.phi_le (B := r * phi X.speed (x' * A ^ 2 / r) / A + P₀ * |x - x'|)
    fun p => ?_).trans (le_of_eq (by field_simp))
  have h3 : 0 ≤ r * phi X.speed (x' * A ^ 2 / r) / A := div_nonneg h0 hA.le
  rcases le_or_gt P₀ |p| with hp | hp
  · exact (h.cap hx hp).trans (by positivity)
  · have h1 : p * (x - x') ≤ P₀ * |x - x'| := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hp.le (abs_nonneg _)
    have h2 := (le_div_iff₀ hA).2 (h.le_phi hx' p)
    linarith

end Slopes

end TetrominoDeposition.Mix.Bins
