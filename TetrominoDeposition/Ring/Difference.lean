/-
Le Chen. Weighted difference of square observables using only second moments. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.WidthContraction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

lemma weighted_difference {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : (Real.sqrt x - Real.sqrt y)^2 ≤ d) (a : ℝ) :
    a * |x-y| ≤ d + a^2/2 * (x+y) := by
  let u := Real.sqrt x
  let v := Real.sqrt y
  have hu : u^2 = x := Real.sq_sqrt hx
  have hv : v^2 = y := Real.sq_sqrt hy
  have hh : (u-v)^2 ≤ d := hd
  rw [← hu,← hv]
  rcases le_total (0:ℝ) (u^2 - v^2) with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [hh,sq_nonneg (u-v-a/2*(u+v)),sq_nonneg (a/2*(u-v))]
  · rw [abs_of_nonpos h]
    nlinarith only [hh,sq_nonneg (u-v+a/2*(u+v)),sq_nonneg (a/2*(u-v))]

lemma average_difference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y D : Ω → ℝ} (ix : Integrable X P) (iy : Integrable Y P) (id' : Integrable D P)
    {a B : ℝ} (ha : 0 < a) (hx : (∫ ω, X ω ∂P) ≤ B) (hy : (∫ ω, Y ω ∂P) ≤ B)
    (hd : (∫ ω, D ω ∂P) ≤ B * a^2)
    (he : ∀ᵐ ω ∂P, a * |X ω - Y ω| ≤ D ω + a^2/2 * (X ω + Y ω)) :
    |(∫ ω, X ω ∂P) - (∫ ω, Y ω ∂P)| ≤ 2*B*a := by
  apply le_of_mul_le_mul_left _ ha
  rw [← integral_sub ix iy]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) ha.le).trans ?_
  rw [← integral_const_mul]
  have ixy : Integrable (fun x => X x + Y x) P := ix.add iy
  have ih : Integrable (fun x => a^2/2 * (X x + Y x)) P := ixy.const_mul _
  have ik : Integrable (fun x => D x + a^2/2 * (X x + Y x)) P := id'.add ih
  refine (integral_mono_ae ((ix.sub iy).abs.const_mul a)
    ik he).trans ?_
  rw [integral_add id' ih,integral_const_mul,integral_add ix iy]
  refine (add_le_add hd (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity))).trans ?_
  exact le_of_eq (by ring)

end TetrominoDeposition.Ring
