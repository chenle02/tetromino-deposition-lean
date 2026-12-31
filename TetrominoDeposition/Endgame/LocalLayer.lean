/-
Le Chen. Recover a real moment from an inverse power tail. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalOuter
public import TetrominoDeposition.Cell.LayerMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

lemma power_moment {Y : Ω → ℝ} (hy : AEMeasurable Y P) (hq : 0 < q)
    (hc : 0 < C) (hb : 0 < B)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | B*z < |Y ω|} ≤ C*z^(-(2*q))) :
    Moment P Y q (2*(C+1)) B := by
  refine ⟨hy,Chord.layer_moment
    (hy.norm.pow_const q)
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by rw [probReal_univ]; linarith)
    (by positivity) ?_⟩
  intro u hu
  have hu' : 0 < u := lt_trans (by positivity) hu
  let z := (u/B^q)^q⁻¹
  have h1 : 1 ≤ z :=
    Real.one_le_rpow ((one_le_div (by positivity)).mpr hu.le) (by positivity)
  have he : z^q = u/B^q := by
    unfold z
    rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ hq.ne',Real.rpow_one]
  have hsub : {ω | u < |Y ω|^q} ⊆ {ω | B*z < |Y ω|} := by
    intro ω h
    change B*z < |Y ω|
    apply lt_of_not_ge
    intro hle
    apply (not_le_of_gt (show u < |Y ω|^q from h))
    apply (Real.rpow_le_rpow (abs_nonneg _) hle hq.le).trans_eq
    rw [Real.mul_rpow hb.le (by positivity),he,mul_div_cancel₀ _ (by positivity)]
  refine ((measureReal_mono hsub).trans (ht z h1)).trans ?_
  rw [show -(2*q) = q*(-2) by ring,Real.rpow_mul (by positivity),he,
    Real.rpow_neg (by positivity),Real.rpow_two,Real.rpow_neg hu'.le,Real.rpow_two]
  have hn : 0 < B^q := by positivity
  field_simp
  linarith

lemma div_power {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (q : ℝ) :
    (x/y)^(-q) = y^q * x^(-q) := by
  rw [Real.div_rpow hx.le hy.le, Real.rpow_neg hy.le,div_inv_eq_mul,mul_comm]

end TetrominoDeposition.Endgame
