/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.StripEnvelope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {J W η ρ z₀ : ℝ}

def stripRatio (H : TailParameters) (A r η ρ p : ℝ) :=
  40000000/A*r⁻¹*η^H.ε*ρ^((1:ℝ)/4-H.δ)*p^(H.ε-1)

lemma strip_ratio (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (ho : RangeOrder H q R A) (hw : |w| < a) (hx : 1 ≤ X) (hL : X ≤ L)
    (hη : 0 < η) (hp : 1 ≤ p) (hh : 0 < h) (hr : 1 ≤ r)
    (he : e = pieceTolerance L (A*h) X)
    (hs : h = r*envelope H v a b L h)
    (hu : envelope H v a w X e ≤
      4*η^H.ε*(X/L)^((1:ℝ)/2-H.δ)*envelope H v a b L h) :
    10000000*(envelope H v a w X (p*e)/(p*e)) ≤ stripRatio H A r η (X/L) p := by
  have hr' := zero_lt_one.trans_le hr
  have hp' := zero_lt_one.trans_le hp
  have ha := zero_lt_one.trans_le ho.big
  have hx' := zero_lt_one.trans_le hx
  have hl := hx'.trans_le hL
  have hρ := div_pos hx' hl
  have he' : 0 < e := he.symm ▸ tolerance_pos (mul_pos ha hh) hx' hl
  have heq : envelope H v a b L h = h/r := by
    exact (eq_div_iff hr'.ne').mpr ((mul_comm _ _).trans hs.symm)
  have h₁ := (envelope_controlled ho.valid hv hf hw hx).growth e p he' hp
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hp'.le _))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂ (mul_pos hp' he').le)
    (by norm_num : (0:ℝ) ≤ 10000000)).trans_eq ?_
  rw [heq,he,pieceTolerance,stripRatio,show (1:ℝ)/4-H.δ = (1/2-H.δ)-1/4 by ring,
    Real.rpow_sub hρ (1/2-H.δ) (1/4),Real.rpow_sub hp',Real.rpow_one]
  field_simp
  ring

end Chord

end TetrominoDeposition.Cell
