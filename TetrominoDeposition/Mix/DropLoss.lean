/-
Le Chen. Proof: step 3 of L:mix-n-41 for one diagram. The exponential
moment of the penalised value over one interval is below one. The sum over the records of the
strip then bounds the speed at the slope p/A strictly below the bound that convexity gives.
Book, Chapter 19. The lemmas of Cell/PhysicalStrictDrop are used at the prices p/d and l/d and
at the exponent d θ, where all products are the sticky ones.
-/
module

public import TetrominoDeposition.Mix.DropUnits
public import TetrominoDeposition.Mix.ExcessScale
public import TetrominoDeposition.Cell.PhysicalConfinement.Deterministic
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Loss
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Limit
import TetrominoDeposition.Cell.PhysicalStrictDrop.Reader
import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Drop

open Graphical Cell
open Ages (Diagram)
open Excess (flatSpeed physical_coe alpha_eq gainAt gainAt_pos gainAt_slope scale_pos scale_gain)
open Cell.PhysicalStrictDrop (Reader Reads Loss rate penalty)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {t A : ℝ}

lemma record_meas (X : Diagram S) (e t : ℝ) : Measurable (slabRecord X e t) :=
  (PhysicalModulus.measurable_modSlab_pair _ _).comp
    (X.clocks.1.1.prodMk (marks_meas.comp X.clocks.2.1))

/-- An exponential moment in physical units. -/
lemma exp_moment {G : Counts × Marks → ℝ} (hG : Measurable G) {e κ D : ℝ}
    (hi : Integrable (fun ω => Real.exp (κ * G (slabRecord X e t ω))) X.law)
    (h : ∫ ω, Real.exp (κ * G (slabRecord X e t ω)) ∂X.law ≤ D) :
    Measurable (fun ω => G (slabRecord X e t ω) / X.d) ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp (X.d * κ * (G (slabRecord X e t ω) / X.d))) ∂X.law) ≤
      ENNReal.ofReal D := by
  have hd := X.d_pos.ne'
  refine ⟨(hG.comp (record_meas X e t)).div_const _, ?_⟩
  have he (ω : S) : X.d * κ * (G (slabRecord X e t ω) / X.d) = κ * G (slabRecord X e t ω) := by
    field_simp
  simp only [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal h

/-- What E:mix-42 gives at one interval, for the price τ and the exponent κ. -/
def RangeMoment (X : Diagram S) (t A κ τ D : ℝ) : Prop :=
  ∀ e z : ℝ, 0 ≤ e → ∃ G : Counts × Marks → ℝ, Measurable G ∧
    let H := fun ω => G (slabRecord X e t ω)
    (∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e t ω cs x y q →
      |(y:ℝ) - z| ≤ A ^ 2 → ∀ l ∈ Icc 0 t, ∀ (b : Bool) (p : ℤ),
        siteOn X e t ω cs x y q l b p → pathValue X t A q + τ * (|(p:ℝ) - y| / A ^ 2) ≤ H ω) ∧
    Integrable (fun ω => Real.exp (κ * H ω)) X.law ∧ ∫ ω, Real.exp (κ * H ω) ∂X.law ≤ D

/-- What L:mix-a31 gives at one interval. -/
def StripMoment (X : Diagram S) (t A ζ M θ δ C : ℝ) : Prop :=
  ∀ e z : ℝ, 0 ≤ e →
    (∃ G : Counts × Marks → ℝ, Measurable G ∧
      let Y := fun ω => G (slabRecord X e t ω)
      (∀ᵐ ω ∂X.law, IsGreatest (stripValues X e t A ζ M z ω) (Y ω)) ∧
      Integrable (fun ω => Real.exp (θ * Y ω)) X.law ∧
      ∫ ω, Real.exp (θ * Y ω) ∂X.law ≤ 1 - δ) ∧
    ∃ G : Counts × Marks → ℝ, Measurable G ∧
      let H := fun ω => G (slabRecord X e t ω)
      (∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e t ω cs x y q →
        |(y:ℝ) - z| ≤ A ^ 2 → pathValue X t A q ≤ H ω) ∧
      Integrable (fun ω => Real.exp (θ * H ω)) X.law ∧
      ∫ ω, Real.exp (θ * H ω) ∂X.law ≤ C

variable {ζ M θ δ C p l C₂ C₄ L e ε a : ℝ} {G : Reader}

/-- One interval costs the factor 1 - δ/2. -/
theorem loss_of_moments (ht : 0 < t) (hA : 0 < A) (hζ : 0 < ζ) (hz : ζ < 1/8) (hl : 0 < l)
    (hp : l < p) (hθ : 0 < θ) (hδ : 0 < δ) (hδ' : δ < 1) (he : 0 < e) (hC : 0 < C) (hC₂ : 0 < C₂)
    (hC₄ : 0 < C₄) (ha : 0 < a)
    (hg : Reads G (X.physical t) (flatSpeed X) A ζ (p / X.d) (l / X.d))
    (h₁ : Real.exp (-(θ * (p-l) * (ζ/4))) * C ≤ δ/8)
    (h₂ : Real.exp (-(θ * L / 2)) * C₂ ≤ δ/8)
    (h₃ : Real.exp (θ * (p+l) * e) * (1-δ) ≤ 1-δ + δ/8)
    (h₄ : a * C₄ + (1/a) * ε ≤ δ/8)
    (hstrip : StripMoment X t A ζ M θ δ C) (hlow : RangeMoment X t A (θ/2) (2*(p+l)) C₂)
    (hhigh : RangeMoment X t A (2*θ) (p+l) C₄)
    (hconf : ∀ (w : Time) (z : ℝ), ∃ E : Set S, MeasurableSet E ∧ X.law.real E ≤ ε ∧ ∀ ω ∉ E,
      PhysicalConfinement.Confined (X.N ω) (X.B ω) w (X.physical t) z (flatSpeed X) A ζ
        (L / X.d) e) :
    Loss X.law X.N X.B G (X.d * θ) δ := by
  have := X.prob
  have hd := X.d_pos
  intro w z
  have hw := start_nonneg X w
  obtain ⟨E, hE, hP, hgood⟩ := hconf w z
  obtain ⟨⟨GY, mY, aY, iY, bY⟩, GH, mH, aH, iH, bH⟩ := hstrip _ z hw
  obtain ⟨G₂, m₂, a₂, i₂, b₂⟩ := hlow _ z hw
  obtain ⟨G₄, m₄, a₄, i₄, b₄⟩ := hhigh _ z hw
  obtain ⟨mY, bY⟩ := exp_moment mY iY bY
  obtain ⟨mH, bH⟩ := exp_moment mH iH bH
  obtain ⟨m₂, b₂⟩ := exp_moment m₂ i₂ b₂
  obtain ⟨m₄, b₄⟩ := exp_moment m₄ i₄ b₄
  have e₁ : X.d * θ * (p / X.d - l / X.d) * (ζ/4) = θ * (p-l) * (ζ/4) := by field_simp
  have e₂ : X.d * θ * (L / X.d) / 2 = θ * L / 2 := by field_simp
  have e₃ : X.d * θ * (p / X.d + l / X.d) * e = θ * (p+l) * e := by field_simp
  have e₄ : 2 * (p / X.d + l / X.d) = 2 * (p+l) / X.d := by ring
  have e₅ : p / X.d + l / X.d = (p+l) / X.d := by ring
  refine PhysicalStrictDrop.slab_loss (z := z) (K := M / X.d) (C := C) (C₂ := C₂) (C₄ := C₄)
    (L := L / X.d) (e := e) (ε := ε) (a := a) X.clocks hg hA hζ hz (div_pos hl hd)
    (div_lt_div_of_pos_right hp hd) (mul_pos hd hθ) hδ hδ' he hC hC₂ hC₄ ha (by rwa [e₁])
    (by rwa [e₂]) (by rwa [e₃]) h₄ hE hP hgood mY ?_ bY mH ?_ bH m₂ ?_ ?_ m₄ ?_ ?_
  · filter_upwards [aY] with ω hω
    exact strip_greatest X ht hω
  · filter_upwards [aH] with ω hω x y q ⟨cs, hr⟩ hy
    have h₅ := hω cs x y q ((path_iff X ht.le).2 hr) hy
    rw [value_eq X ht.le] at h₅
    rwa [le_div_iff₀' hd]
  · filter_upwards [a₂] with ω hω
    rw [e₄]
    exact range_le X ht.le hω
  · rwa [mul_div_assoc]
  · filter_upwards [a₄] with ω hω
    rw [e₅]
    exact range_le X ht.le hω
  · rwa [show 2 * (X.d * θ) = X.d * (2 * θ) by ring]

/-- **Step 3 of L:mix-n-41.** The loss is impossible for p ≥ 1. -/
theorem loss_absurd {r : ℝ} (hA : IsScale X t A) (ht : 0 < t) (hζ : 0 < ζ) (hl : 0 < l) (hp : 1 ≤ p)
    (hθ : 0 < θ) (hr : 0 < r) (hr' : r < 1) (heq : rate θ δ l ζ = ENNReal.ofReal r)
    (hg : Reads G (X.physical t) (flatSpeed X) A ζ (p / X.d) (l / X.d))
    (hL : Loss X.law X.N X.B G (X.d * θ) δ) : False := by
  have := X.prob
  have hd := X.d_pos
  have hA0 := scale_pos hA
  have hT : 0 < (X.physical t : ℝ) := by
    rw [physical_coe X ht.le]
    exact div_pos ht X.pos
  have he : rate (X.d * θ) δ (l / X.d) ζ = ENNReal.ofReal r := by
    have h : X.d * θ * (l / X.d) * ζ / 3 = θ * l * ζ / 3 := by field_simp
    rw [← heq]
    simp only [rate, penalty, h]
  have h₁ := PhysicalStrictDrop.speed_bound (v := velocity X.law X.N (marks ∘ X.B)) X.clocks rfl hg
    hL hT hA0 hζ (div_pos hl hd) (mul_pos hd hθ) hr he
  have h₂ : p ≤ t * gainAt X (p / A) / A := by
    have h := gainAt_slope X (one_div_pos.2 hA0) (div_le_div_of_nonneg_right hp hA0.le)
    rw [mul_div_assoc', mul_one_div, div_le_div_iff_of_pos_right hA0] at h
    rw [le_div_iff₀ hA0]
    calc p * A = t * (gainAt X (1/A) * p) := by
          rw [← mul_assoc, scale_gain hA, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left h ht.le
  have h₃ : X.d * θ * ((X.physical t : ℝ) *
      Shells.Variables.kappa (velocity X.law X.N (marks ∘ X.B)) (p / X.d / A) / A - p / X.d) =
        θ * (t * gainAt X (p / A) / A - p) := by
    have hq : p / X.d / A = p / A / X.d := div_right_comm _ _ _
    rw [Shells.Variables.kappa, physical_coe X ht.le, alpha_eq, gainAt, Diagram.speed,
      Diagram.speed, zero_div, hq]
    field_simp
    ring
  rw [h₃] at h₁
  exact absurd (h₁.trans_lt (Real.log_neg hr hr'))
    (not_lt.2 (mul_nonneg hθ.le (sub_nonneg.2 h₂)))

end TetrominoDeposition.Mix.Drop
