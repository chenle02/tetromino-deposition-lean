/-
Le Chen. Three tests at zero slope in physical units. Book, Chapters 14, 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalTestMaximum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Ages Shells.Variables

namespace PhysicalTest

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (X : Diagram Ω)

lemma first (t : Time) (K : ℝ)
    (ha : ∀ s : Time, s ≤ t → (∫ ω, |S X 0 0 s ω - (s:ℝ) * speedV X 0| ∂X.law) ≤ K)
    (p : ℝ) (hp : p ∈ Icc 0 (duration X t)) :
    (∫ ω, |X.score 0 p 0 0 ω - p * X.speed 0| ∂X.law) ≤ X.d*K := by
  have hs : X.physical p ≤ t := by
    apply NNReal.coe_le_coe.mp
    exact le_of_mul_le_mul_left ((duration_physical X hp.1).le.trans hp.2) X.pos
  suffices ∀ s : Time, s ≤ t → (∫ ω, |X.score 0 (duration X s) 0 0 ω -
      duration X s * X.speed 0| ∂X.law) ≤ X.d*K by
    simpa only [duration_physical X hp.1] using this _ hs
  intro s hs'
  simp only [flat, abs_mul, abs_of_pos X.d_pos]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (ha s hs') X.d_pos.le

lemma ratio (K h : ℝ) : X.d*K/(X.d*h) = K/h :=
  mul_div_mul_left _ _ X.d_pos.ne'

lemma to_sticky {t : Time} {η h K : ℝ} (hh : 0 < X.d*h) (hK : 1 ≤ X.d*K)
    (htest : directionTests X.law X.N X.B (speedV X 0) t η h K) :
    X.TestAt η 0 (duration X t) (X.d*h) (X.d*K) := by
  have hpos := pos_of_mul_pos_right hh X.d_pos.le
  have kpos := pos_of_mul_pos_right (zero_lt_one.trans_le hK) X.d_pos.le
  have hb : 0 ≤ K/h := by positivity
  obtain ⟨ha,hi,hm,ht⟩ := htest
  refine ⟨first X t K ha, ?_, ?_, ?_⟩
  · simp only [ratio, rise_id X t hb, mul_pow]
    exact hi.const_mul (X.d^2)
  · simp only [ratio, rise_id X t hb, mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  · simp only [pair, mul_lt_mul_iff_right₀ X.d_pos]
    exact ht

end PhysicalTest

end TetrominoDeposition.Cell
