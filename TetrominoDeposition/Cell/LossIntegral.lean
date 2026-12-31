/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampLoss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

lemma young_first (hg : MemLp G 2 P) (hs : 0 < S) (hp : P.real E ≤ p)
    (hh : (∫ ω in E, G ω^2 ∂P) ≤ 48*p*S^2) :
    (∫ ω in E, |G ω| ∂P) ≤ 25*p*S := by
  have h : (∫ ω in E, 2*S*|G ω| ∂P) ≤ ∫ ω in E, G ω^2 + S^2 ∂P := by
    apply integral_mono (((hg.integrable one_le_two).abs.restrict).const_mul _)
      (hg.integrable_sq.restrict.add (integrable_const _))
    intro ω
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|G ω|-S),sq_abs (G ω)]
  rw [integral_const_mul,integral_add hg.integrable_sq.restrict
    (integrable_const _),setIntegral_const,smul_eq_mul] at h
  have hp' := measureReal_nonneg.trans hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*S)
  linarith only [h,hh,mul_le_mul_of_nonneg_right hp (sq_nonneg S),
    mul_nonneg hp' (sq_nonneg S)]

lemma Thin.first (hs : Thin P G π q S) (hR : 1 ≤ R) (hπ : 0 < π)
    (hq : 100 ≤ q) (hS : 0 < S) (he : P.real E ≤ R^(-(10000:ℝ))*π) :
    (∫ ω in E, |G ω| ∂P) ≤ 25*R^(-(8000:ℝ))*S*π := by
  have hr := zero_lt_one.trans_le hR
  have hm := (tiny_mass hR hπ hq measureReal_nonneg he).1
  have hu := hs.tiny hR hπ hq he
  have h₁ : (∫ ω in E, G ω^2 ∂P) ≤ 48*(R^(-(8000:ℝ))*π)*S^2 := by
    linarith only [hu,show 0 ≤ R^(-(8000:ℝ))*S^2*π by positivity]
  exact (young_first hs.square hS hm h₁).trans_eq (by ring)

end Chord

end TetrominoDeposition.Cell
