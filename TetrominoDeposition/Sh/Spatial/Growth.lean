/-
Le Chen. D. Adapted from Cell/FlatIncrementsClosure, even_moment.
-/
module

public import TetrominoDeposition.Sh.Spatial.Powers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell.Competition Cell.FlatIncrements

lemma even_moment (ha : AnchorMoments.{u}) (hi : AnchorPriceIdentity.{u}) (h : Clocks P N)
    {t : Time} (ht : 2 ≤ t) {C Kb : ℕ → ℝ}
    (hw : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ,
      let g := fun a : ℤ => (1 + |(a:ℝ)|)^p * anchorPriceGain P N t n a
      Summable g ∧ ∑' a, g a ≤ C p *
        (∫ ω, (1 + |anchorDiff N t n ω|)^(p+2) ∂P) ^ ((p:ℝ)/(p+2)))
    (hb : ∀ p : ℕ, (∫ ω, |anchorDiff N t 1 ω|^p ∂P) ≤ Kb p)
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ n, 1 ≤ n → ∫ ω, |anchorDiff N t n ω|^(2*p) ∂P ≤
      growthConstant p (C (2*p-2)) (Kb (2*p)) * (n:ℝ)^p := by
  have hp2 : 2*p-2+2 = 2*p := by omega
  have hexp : (((2*p-2 : ℕ) : ℝ)) / (((2*p-2 : ℕ) : ℝ) + 2) = 1 - (p:ℝ)⁻¹ := by
    have hpr : (1:ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  have hX (n : ℕ) := fixed_diff ha h t n (2*p)
  have hint : ∀ n, 1 ≤ n → Integrable (fun ω => |anchorDiff N t n ω|^(2*p)) P := fun n _ => by
    simpa only [Real.norm_eq_abs] using (hX n).integrable_norm_pow (by omega)
  have hS1 : ∀ n, 1 ≤ n → Integrable (fun ω => (1 + |anchorDiff N t n ω|)^(2*p)) P := by
    intro n hn
    refine Integrable.mono' (((integrable_const (1:ℝ)).add (hint n hn)).const_mul (2^(2*p)))
      ((by fun_prop : Continuous fun x : ℝ => (1 + |x|)^(2*p)).measurable.comp_aemeasurable
        (hX n).aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_add_pow_le (2*p) _
  have key := growth_of_increments hp (C := C (2*p-2)) (K₁ := Kb (2*p))
    (B := fun n => ∫ ω, |anchorDiff N t n ω|^(2*p) ∂P)
    (S := fun n => ∫ ω, (1 + |anchorDiff N t n ω|)^(2*p) ∂P)
    (d := anchorPriceGain P N t)
    (fun n _ => integral_nonneg fun ω => by positivity)
    (fun n hn => ⟨integral_nonneg fun ω => by positivity, by
      calc ∫ ω, (1 + |anchorDiff N t n ω|)^(2*p) ∂P
          ≤ ∫ ω, 2^(2*p) * (1 + |anchorDiff N t n ω|^(2*p)) ∂P :=
            integral_mono (hS1 n hn) (((integrable_const (1:ℝ)).add (hint n hn)).const_mul _)
              fun ω => one_add_pow_le (2*p) _
        _ = 2^(2*p) * (1 + ∫ ω, |anchorDiff N t n ω|^(2*p) ∂P) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hint n hn)]; simp⟩)
    (fun n hn => (hi Ω P N h t ht n hn).2.2.2.1)
    (fun n hn => by
      have hsum (m : ℕ) (hm : 1 ≤ m) :
          HasSum (fun a : ℤ => curvature (2*p) a * (anchorHinge P N t m a - max (-(a:ℝ)) 0))
            (∫ ω, anchorDiff N t m ω ^ (2*p) ∂P) := by
        have H := hi Ω P N h t ht m hm
        have hpow : Integrable (fun ω => anchorDiff N t m ω ^ (2*p)) P := by
          simpa only [Even.pow_abs (even_two_mul p)] using hint m hm
        exact expansion_mean (H.1.integrable one_le_two) H.2.1 H.2.2.1 hpow
          (even_two_mul p) (by omega)
      simp only [Even.pow_abs (even_two_mul p)]
      refine ((hsum (n+1) (by omega)).sub (hsum n hn)).congr_fun ?_
      intro a
      unfold anchorPriceGain
      ring)
    (fun n hn => (hw n hn (2*p-2)).1)
    (fun n hn => by
      have := (hw n hn (2*p-2)).2
      simp only [hp2, hexp] at this
      exact this)
    (hb (2*p))
  exact key

end TetrominoDeposition.Sh.AnchorMoment
