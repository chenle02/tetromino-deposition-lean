/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LossIntegral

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

omit [IsProbabilityMeasure P] in
lemma difference_square (hf : Thin P F π q S) (hg : Thin P G π q S)
    (hR : 1 ≤ R) (hπ : 0 < π) (hq : 100 ≤ q)
    (he : P.real E ≤ R^(-(10000:ℝ))*π) :
    (∫ ω in E, ((F-G) ω)^2 ∂P) ≤ 48*R^(-(8000:ℝ))*S^2*π := by
  have h : (∫ ω in E, ((F-G) ω)^2 ∂P) ≤
      ∫ ω in E, 2*(F ω^2+G ω^2) ∂P := by
    apply integral_mono (hf.square.sub hg.square).integrable_sq.restrict
      ((hf.square.integrable_sq.restrict.add hg.square.integrable_sq.restrict).const_mul _)
    intro ω
    simp only [Pi.sub_apply,Pi.add_apply]
    nlinarith [sq_nonneg (F ω+G ω)]
  rw [integral_const_mul,integral_add hf.square.integrable_sq.restrict
    hg.square.integrable_sq.restrict] at h
  linarith only [h,hf.tiny hR hπ hq he,hg.tiny hR hπ hq he]

lemma difference_excess (hf : Thin P F π q S) (hg : Thin P G π q S)
    (hR : 1 ≤ R) (hπ : 0 < π) (hq : 100 ≤ q) (hS : 0 < S)
    (hC : 48 ≤ C) (he : P.real {ω | Z < |(F-G) ω|} ≤ R^(-(10000:ℝ))*π) :
    excessMoments P (F-G) Z R π C S := by
  have hr := zero_lt_one.trans_le hR
  have hu := difference_square hf hg hR hπ hq he
  refine ⟨he,hu.trans (by gcongr),?_⟩
  have hm := (tiny_mass hR hπ hq measureReal_nonneg he).1
  refine (young_first (hf.square.sub hg.square) hS hm (hu.trans_eq (by ring))).trans ?_
  rw [show 25*(R^(-(8000:ℝ))*π)*S = 25*R^(-(8000:ℝ))*S*π by ring]
  have h : (25:ℝ) ≤ C := by linarith
  gcongr

end Chord

end TetrominoDeposition.Cell
