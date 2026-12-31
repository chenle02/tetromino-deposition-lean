/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/ShortOrder.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.ShortPrice

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s t : Time} {h : ℝ}

lemma short_moment {lam : ℝ} {C : ℝ → ℝ} (hb : Positions.CountMoments.{u} lam C)
    (hc : Clocks P N) (t s : Time) (p : ℕ) (hh : 1 ≤ h) :
    let Z := fun w => (count (N w) t (t-s) h : ℝ≥0∞) ^ (p+2)
    (∀ᵐ w ∂P, (sites (N w) t (t-s) h).Finite) ∧ AEMeasurable Z P ∧
      (∫⁻ w, Z w ∂P) ≤ ENNReal.ofReal
        (C (↑(p+2 : ℕ)) * Real.exp (C (↑(p+2 : ℕ)) * h ^ (1-lam))) := by
  intro Z
  obtain ⟨hf,hm,hi,he⟩ :=
    hb (↑(p+2 : ℕ)) (by exact_mod_cast (by omega : 1 ≤ p+2)) Ω P N hc t (t-s)
      tsub_le_self h hh
  refine ⟨hf, ((MeasurableEmbedding.natCast (α := ℝ≥0∞)).measurable.comp_aemeasurable
    hm).pow_const _, ?_⟩
  simp only [Real.rpow_natCast] at hi he
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal he)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => by positivity)]
  simp only [Z, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, le_refl]

lemma short_at (ins : Inputs.{u}) {lam : ℝ} {C : ℝ → ℝ}
    (hb : Positions.CountMoments.{u} lam C) (hc : Clocks P N) (hst : s ≤ t)
    (n p : ℕ) (hh : 1 ≤ h) :
    let L := C (↑(p+2 : ℕ)) * Real.exp (C (↑(p+2 : ℕ)) * h ^ (1-lam))
    (∑' a, weight p a * Gains.M t s n a h P N) ≤
      ENNReal.ofReal (9*h * (1+h)^p) * (ENNReal.ofReal (scale P N t n p) *
        ((1 + ENNReal.ofReal L) + (1 + ENNReal.ofReal L))) := by
  intro L
  obtain ⟨Z,hZ,hz,hz'⟩ := normalize ins hc t n p
  obtain ⟨f₀,m₀,b₀⟩ := short_moment hb hc t s p hh
  obtain ⟨f₁,_,b₁⟩ := short_moment hb (shifted_clocks hc n) t s p hh
  let A := fun w => (count (N w) t (t-s) h : ℝ≥0∞) ^ (p+2)
  let B := fun w => (count (shift n (N w)) t (t-s) h : ℝ≥0∞) ^ (p+2)
  refine (short_price hc hst n p hh f₀ f₁).trans ?_
  refine le_trans (b := ∫⁻ w, ENNReal.ofReal (9*h * (1+h)^p) *
    (ENNReal.ofReal (scale P N t n p) * ((Z w + A w) + (Z w + B w))) ∂P) ?_ ?_
  · refine lintegral_mono fun w => mul_le_mul_right ?_ _
    rw [mul_add, mul_add]
    exact add_le_add (hz' w _) (hz' w _)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' (f := fun w => Z w + A w) (hZ.add m₀), lintegral_add_left' hZ,
      lintegral_add_left' hZ, hz]
    exact mul_le_mul_right (mul_le_mul_right
      (add_le_add (add_le_add le_rfl b₀) (add_le_add le_rfl b₁)) _) _

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
