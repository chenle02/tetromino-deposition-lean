/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Growth.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Powers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.UprightSpatial.Moments

open Graphical Upright
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell.Competition Cell.FlatIncrements

lemma even_moment (ha : AnchorMoments.{u}) (hi : Ties.Identity.{u}) (h : Clocks P N)
    {t : Time} (ht : 2 ≤ t) {C Kb : ℕ → ℝ}
    (hw : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ,
      let g := fun a : ℤ => (1 + |(a:ℝ)/4|)^p * Ties.gain P N t n a
      Summable g ∧ ∑' a, g a ≤ C p *
        (∫ ω, (1 + |Ties.diff N t n ω|)^(p+2) ∂P) ^ ((p:ℝ)/(p+2)))
    (hb : ∀ p : ℕ, (∫ ω, |Ties.diff N t 1 ω|^p ∂P) ≤ Kb p)
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ n, 1 ≤ n → ∫ ω, |Ties.diff N t n ω|^(2*p) ∂P ≤
      growthConstant p (C (2*p-2)) (Kb (2*p)) * (n:ℝ)^p := by
  have hp2 : 2*p-2+2 = 2*p := by omega
  have hexp : (((2*p-2 : ℕ) : ℝ)) / (((2*p-2 : ℕ) : ℝ) + 2) = 1 - (p:ℝ)⁻¹ := by
    have hpr : (1:ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  have hX (n : ℕ) := fixed_diff ha h t n (2*p)
  have hint : ∀ n, 1 ≤ n → Integrable (fun ω => |Ties.diff N t n ω|^(2*p)) P := fun n _ => by
    simpa only [Real.norm_eq_abs] using (hX n).integrable_norm_pow (by omega)
  have hS1 : ∀ n, 1 ≤ n → Integrable (fun ω => (1 + |Ties.diff N t n ω|)^(2*p)) P := by
    intro n hn
    refine Integrable.mono' (((integrable_const (1:ℝ)).add (hint n hn)).const_mul (2^(2*p)))
      ((by fun_prop : Continuous fun x : ℝ => (1 + |x|)^(2*p)).measurable.comp_aemeasurable
        (hX n).aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_add_pow_le (2*p) _
  let d := fun (n : ℕ) (a : ℤ) => 4 * Ties.gain P N t n a / 4^(2*p)
  have hd (n : ℕ) (hn : 1 ≤ n) (a : ℤ) : 0 ≤ d n a :=
    div_nonneg (mul_nonneg (by norm_num) ((hi Ω P N h t ht n hn).2.2.2.1 a)) (by positivity)
  have hsum' (n : ℕ) (hn : 1 ≤ n) :
      let f := fun a : ℤ => (1+|(a:ℝ)|)^(2*p-2) * d n a
      Summable f ∧ ∑' a, f a ≤ C (2*p-2) *
        (∫ ω, (1+|Ties.diff N t n ω|)^(2*p) ∂P) ^ (1-(p:ℝ)⁻¹) := by
    intro f
    let g := fun a : ℤ => (1+|(a:ℝ)/4|)^(2*p-2) * Ties.gain P N t n a
    have hg := hw n hn (2*p-2)
    have hle (a : ℤ) : f a ≤ g a := by
      have ha := (hi Ω P N h t ht n hn).2.2.2.1 a
      have hb := pow_le_pow_left₀ (show (0:ℝ) ≤ 1+|(a:ℝ)| by positivity)
        (show 1+|(a:ℝ)| ≤ 4*(1+|(a:ℝ)/4|) by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]; linarith)
        (2*p-2)
      unfold f g d
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
      rw [mul_pow, show (4:ℝ)^(2*p) = 4^(2*p-2)*4^2 by rw [← pow_add,hp2]]
      have hpos : 0 ≤ (4:ℝ)^(2*p-2) * (1+|(a:ℝ)/4|)^(2*p-2) * Ties.gain P N t n a := by positivity
      linarith
    have hf : Summable f := Summable.of_nonneg_of_le
      (fun a => mul_nonneg (by positivity) (hd n hn a)) hle hg.1
    refine ⟨hf,(hf.tsum_le_tsum hle hg.1).trans ?_⟩
    simpa only [hp2,hexp] using hg.2
  have key := growth_of_increments hp (C := C (2*p-2)) (K₁ := Kb (2*p))
    (B := fun n => ∫ ω, |Ties.diff N t n ω|^(2*p) ∂P)
    (S := fun n => ∫ ω, (1 + |Ties.diff N t n ω|)^(2*p) ∂P)
    (d := d)
    (fun n _ => integral_nonneg fun ω => by positivity)
    (fun n hn => ⟨integral_nonneg fun ω => by positivity, by
      calc ∫ ω, (1 + |Ties.diff N t n ω|)^(2*p) ∂P
          ≤ ∫ ω, 2^(2*p) * (1 + |Ties.diff N t n ω|^(2*p)) ∂P :=
            integral_mono (hS1 n hn) (((integrable_const (1:ℝ)).add (hint n hn)).const_mul _)
              fun ω => one_add_pow_le (2*p) _
        _ = 2^(2*p) * (1 + ∫ ω, |Ties.diff N t n ω|^(2*p) ∂P) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hint n hn)]; simp⟩)
    hd
    (fun n hn => by
      have hsum (m : ℕ) (hm : 1 ≤ m) :
          HasSum (fun a : ℤ => curvature (2*p) a * (4 * Ties.hinge P N t m a - max (-(a:ℝ)) 0) / 4^(2*p))
            (∫ ω, Ties.diff N t m ω ^ (2*p) ∂P) := by
        have H := hi Ω P N h t ht m hm
        have hpow : Integrable (fun ω => Ties.diff N t m ω ^ (2*p)) P := by
          simpa only [Even.pow_abs (even_two_mul p)] using hint m hm
        exact expansion_quarters (H.1.integrable one_le_two) H.2.1 H.2.2.1 hpow
          (even_two_mul p) (by omega)
      simp only [Even.pow_abs (even_two_mul p)]
      refine ((hsum (n+1) (by omega)).sub (hsum n hn)).congr_fun ?_
      intro a
      unfold d Ties.gain
      ring)
    (fun n hn => (hsum' n hn).1)
    (fun n hn => (hsum' n hn).2)
    (hb (2*p))
  exact key

end TetrominoDeposition.Sh.UprightSpatial.Moments
