/-
Le Chen. L:mix-repeat, the charge. The cut dual cost in film units has the properties
`Charge`, with one slope bound and one β for all fractions, in sticky units. Then the powers
of `power_costs` have all their conditions in sticky units, where the fraction occurs only
through the width A. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutDual
public import TetrominoDeposition.Mix.FilmGood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Repeated

open Graphical (Time)
open Ages (Diagram)

universe v

section OneDiagram

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {qs lam β K : ℝ}

/-- **`Charge` for the film.** The unit of time pays α β, so a piece pays β for each unit of its
sticky length. -/
theorem charge_of_supports (h : Supports X qs lam) (hK : lam ≤ K)
    (out : ∀ q : ℝ, qs / 4 ≤ |q| → 4 * β * (1 + |q|) ≤ cutDual X qs lam q) :
    Charge (filmCharge X qs lam) (K / X.d) (X.α * qs / 4) (β / X.d) X.α := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hα := X.pos
  have hK0 : 0 ≤ K := h.lam_nonneg.trans hK
  refine ⟨fun l z hl => div_nonneg (mul_nonneg (mul_nonneg hα.le hl) (h.nonneg _)) hd.le,
    fun l _ => ?_, fun l y z hl => ?_, fun l z hl hz => ?_⟩
  · rw [filmCharge, neg_zero, zero_div, h.zero, mul_zero, zero_div]
  · rw [filmCharge, filmCharge, div_mul_eq_mul_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    rcases hl.eq_or_lt with rfl | hl
    · simp only [mul_zero, zero_mul, zero_add]
      exact mul_nonneg hK0 (abs_nonneg _)
    have hm : 0 < X.α * l := mul_pos hα hl
    have h1 := mul_le_mul_of_nonneg_left (h.lip (-y / (X.α * l)) (-z / (X.α * l))) hm.le
    have h2 : |-y / (X.α * l) - -z / (X.α * l)| = |y - z| / (X.α * l) := by
      rw [← sub_div, abs_div, abs_of_pos hm, neg_sub_neg, abs_sub_comm]
    have h3 : X.α * l * (lam * (|y - z| / (X.α * l))) = lam * |y - z| := by field_simp
    rw [h2, mul_add, h3] at h1
    linarith [mul_le_mul_of_nonneg_right hK (abs_nonneg (y - z))]
  · have hm : 0 < X.α * l := mul_pos hα hl
    have h1 : |-z / (X.α * l)| = |z| / (X.α * l) := by rw [abs_div, abs_neg, abs_of_pos hm]
    have h2 := out (-z / (X.α * l)) (by rw [h1, le_div_iff₀ hm]; linarith)
    rw [h1] at h2
    rw [filmCharge, le_div_iff₀ hd]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 hm.le)
    field_simp

end OneDiagram

/-- **The charge, uniform in the fraction.** One slope bound K, one first age r₁ and, for each age
rs from r₁ on, one β. The scale at rs and the supporting slope are those of `UniformCosts`. -/
theorem uniform_charge (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v}) :
    ∃ K r₁ : ℝ, 0 < K ∧ 1 ≤ r₁ ∧ ∀ rs : ℝ, r₁ ≤ rs → ∃ β : ℝ, 0 < β ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A lam : ℝ), IsScale X rs A →
        let qs := A ^ 2 / rs
        1 / rs ≤ qs ∧ qs ≤ 1/2 ∧
        ((∀ q : ℝ, |q| ≤ qs → BddAbove (Shells.Dual.values X.speed q)) →
          lam * qs - (X.speed lam - X.speed 0) = Shells.Dual.phi X.speed qs →
          (∀ q, 0 ≤ cutDual X qs lam q) ∧
          Charge (filmCharge X qs lam) (K / X.d) (X.α * qs / 4) (β / X.d) X.α) := by
  obtain ⟨r₁, h1, price⟩ := cone_price hs hr
  refine ⟨2 * (1 + 8 * (Real.exp 1 + 1)), r₁, by positivity, h1, fun rs hrs => ?_⟩
  obtain ⟨β, hβ, price⟩ := price rs hrs
  refine ⟨β, hβ, fun S _ X A lam hA => ?_⟩
  obtain ⟨low, high, out⟩ := price S X A lam hA
  refine ⟨low, high, fun hb ht => ?_⟩
  have h : Supports X (A ^ 2 / rs) lam :=
    ⟨(one_div_pos.2 (by linarith)).trans_le low, hb, ht⟩
  exact ⟨h.nonneg, charge_of_supports h (h.lam_le high) (out h)⟩

section Sticky

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {W : ℝ → ℝ}
  {t₀ qs lam ε C b z ε₁ R₁ Λ E₁ er K β H g h : ℝ} {k m : ℕ} {A₀ B₀ D L : Time}
  {Y V : Finset ℤ} {U J T I₁ : Set ℤ} {c : ℤ → ℝ}

lemma film_speed_nonneg : 0 ≤ launchSpeed X := by
  have := X.prob
  simpa [launchSpeed] using Cell.velocity_abs X.clocks X.pos 0

/-- **The powers in sticky units.** The error er, the heights H, g and h and the charge c of the
starting sites are sticky costs. The fraction does not occur in the conditions on the constants
except through the speed qs, the bound of the width and the bounded number speed 0. -/
theorem power_sticky (hD : 1 ≤ D) (hDL : D ≤ L) (hL : A₀ + L ≤ B₀)
    (hcost : X.law.real (costsHold X W t₀ qs lam ε C k A₀ (B₀ - A₀) b z)ᶜ ≤ ε₁)
    (hV : ∀ x ∈ I₁, ∀ y : ℤ, |(y:ℝ) - x| ≤ 30 * ((B₀:ℝ) - A₀) → y ∈ V)
    (hY : ∀ x ∈ V, ∀ y : ℤ, |(y:ℝ) - x| ≤ 30 * ((B₀:ℝ) - A₀) → y ∈ Y)
    (hz : ∀ x ∈ V, |(x:ℝ) - z| ≤ R₁) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hΛ : b + Real.log (2 + ((B₀:ℝ) - A₀)) +
      Real.log (2 + R₁ / W (max ((B₀:ℝ) - A₀) t₀) ^ 2) ≤ Λ)
    (hdual : ∀ q, 0 ≤ cutDual X qs lam q)
    (hW : ∀ h : ℝ, 0 < h → h ≤ L → 0 ≤ W (max h t₀) ∧ W (max h t₀) ≤ E₁)
    (cut : C * Λ ^ k ≤ D) (err : C * E₁ * Λ ^ k ≤ er)
    (hP : Charge (filmCharge X qs lam) (K / X.d) (X.α * qs / 4) (β / X.d) X.α)
    (hK : 0 ≤ K) (hq : 0 ≤ qs) (hβ : 0 < β) (her : 0 ≤ er) (hε : 0 ≤ ε) (hε' : ε ≤ 1/4)
    (hc : ∀ x x' : ℤ, c x' ≤ c x + β*|(x':ℝ)-x|) (hc0 : ∀ x, 0 ≤ c x) (hcU : ∀ x ∈ U, c x = 0)
    (hI : ∀ x, c x ≤ H+g → x ∈ I₁) (hU : ∀ x, c x ≤ H → ∃ x' ∈ U, β*|(x':ℝ)-x| ≤ c x)
    (hJV : J ⊆ (V : Set ℤ)) (hUJ : U ⊆ J)
    (hlong : H + er < 3*β*L) (hcone : 1 ≤ 3/4*qs*D) (hcone' : H/β ≤ 3/4*qs*L)
    (g₁ : 4*ε*(H+er) + 2*K + 4*er ≤ g)
    (g₂ : β + β*qs/4*D + D*(X.speed 0 + 50) + 4*er ≤ g)
    (hh : 0 ≤ h) (hg0 : 0 ≤ g) (hH : 4*m*h < H) (hg : g < h) :
    X.law.real (joinedIn X A₀ B₀ U T univ (L * (X.speed 0 + 50) + H))ᶜ ≤
      X.law.real (joinedIn X A₀ B₀ U T J h)ᶜ ^ m +
        (ε₁ + 9 * Y.card * Real.exp (-3 * D)) := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hα := X.pos
  have dne := hd.ne'
  have ane := hα.ne'
  have dv : ∀ {x y : ℝ}, x / X.d ≤ y / X.d ↔ x ≤ y := div_le_div_iff_of_pos_right hd
  have key := power_costs X (er := er / X.d) (H := H / X.d) (g := g / X.d) (h := h / X.d)
    (c := fun x => c x / X.d) (T := T) (m := m) hD hDL hL hcost hV hY hz hb hC hΛ hdual hW cut
    (by rwa [mul_div_cancel₀ _ dne]) hα hP (film_speed_nonneg X) (div_nonneg hK hd.le)
    (by positivity) (div_pos hβ hd) (div_nonneg her hd.le) hε hε'
    (fun x x' => by
      rw [div_mul_eq_mul_div, ← add_div, dv]; exact hc x x')
    (fun x => div_nonneg (hc0 x) hd.le) (fun x hx => by simp [hcU x hx])
    (fun x hx => hI x (by rwa [← add_div, dv] at hx))
    (fun x hx => by
      obtain ⟨x', h1, h2⟩ := hU x (dv.1 hx)
      exact ⟨x', h1, by rwa [div_mul_eq_mul_div, dv]⟩)
    hJV hUJ
    (by
      rw [mul_div_cancel₀ _ ane, ← add_div, show 3 * (β / X.d) * L = 3 * β * L / X.d by ring]
      exact div_lt_div_of_pos_right hlong hd)
    (by
      have e1 : X.α * qs / 4 * (D / X.α) = qs / 4 * D := by field_simp
      have e2 : qs * X.α * (D / X.α) = qs * D := by field_simp
      rw [e1, e2]; linarith)
    (by
      have e1 : X.α * qs / 4 * (L / X.α) = qs / 4 * L := by field_simp
      have e2 : qs * X.α * (L / X.α) = qs * L := by field_simp
      have e3 : H / X.d / (β / X.d) = H / β := div_div_div_cancel_right₀ dne _ _
      rw [e1, e2, e3]; linarith)
    (by have := mul_nonneg hα.le hq; linarith)
    (by
      rw [show 2 * ε * (2 * (H / X.d + er / X.d)) + 2 * (K / X.d) + 4 * (er / X.d) =
        (4 * ε * (H + er) + 2 * K + 4 * er) / X.d by ring, dv]
      exact g₁)
    (by
      have e1 : β / X.d * (X.α * qs / 4) * (D / X.α) = β * qs / 4 * D / X.d := by field_simp
      rw [e1, ← mul_div_assoc, ← add_div, ← add_div, ← add_div, dv]
      exact g₂)
    (div_nonneg hh hd.le) (div_nonneg hg0 hd.le)
    (by rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hH hd)
    (div_lt_div_of_pos_right hg hd)
  rwa [mul_div_cancel₀ _ dne, mul_div_cancel₀ _ dne] at key

end Sticky

end TetrominoDeposition.Mix.Repeated
