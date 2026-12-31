/-
Le Chen. Choosing a median by its upper tail, allowing atoms. Book, Chapter 14.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → ℝ} {B m a : ℝ}

private lemma cut_half (h : P.real {ω | a < f ω} ≤ 1/2) :
    1/2 ≤ P.real {ω | f ω ≤ a} := by
  have he : {ω | a < f ω} ∪ {ω | f ω ≤ a} = univ :=
    eq_univ_of_forall fun ω => lt_or_ge a (f ω)
  have hp := measureReal_union_le (μ := P) {ω | a < f ω} {ω | f ω ≤ a}
  rw [he,probReal_univ] at hp
  linarith only [hp,h]

/-- The median lies within two second-moment units of the reference point.
Only the tail probabilities at strictly shifted cuts are needed. -/
lemma cut_median_pick (hB : 0 < B) (hi : Integrable (fun ω => (f ω-m)^2) P)
    (hv : (∫ ω,(f ω-m)^2 ∂P) ≤ B^2) :
    ∃ q : ℝ, |m-q| ≤ 2*B ∧ ∀ t : ℝ, 0 < t →
      1/2 ≤ P.real {ω | f ω ≤ q+t} ∧ 1/2 ≤ P.real {ω | q-t < f ω} := by
  have ht : P.real {ω | (2*B)^2 ≤ (f ω-m)^2} ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*B)^2)
    refine (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      hi _).trans (hv.trans_eq ?_)
    ring
  let S := {x : ℝ | P.real {ω | x < f ω} ≤ 1/2}
  have hu : m+2*B ∈ S := by
    refine (measureReal_mono ?_).trans (ht.trans (by norm_num))
    intro ω hω
    change m+2*B < f ω at hω
    exact pow_le_pow_left₀ (by positivity : 0 ≤ 2*B) (show 2*B ≤ f ω-m by linarith only [hω]) 2
  have hlo : m-2*B ∈ lowerBounds S := by
    intro x hx
    have he := cut_half (show P.real {ω | x < f ω} ≤ 1/2 from hx)
    by_contra! h
    have hl : P.real {ω | f ω ≤ x} ≤ 1/4 := by
      refine (measureReal_mono ?_).trans ht
      intro ω hω
      change f ω ≤ x at hω
      change (2*B)^2 ≤ (f ω-m)^2
      rw [← neg_sq (f ω-m)]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [h,hω]) 2
    linarith only [he,hl]
  have hb : BddBelow S := ⟨_,hlo⟩
  have hn : S.Nonempty := ⟨_,hu⟩
  refine ⟨sInf S,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [csInf_le hb hu]
  · linarith only [le_csInf hn hlo]
  intro t ht'
  obtain ⟨x,hx,hle⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ ht')
  constructor
  · refine cut_half ((measureReal_mono ?_).trans (show P.real {ω | x < f ω} ≤ 1/2 from hx))
    exact fun ω hω => hle.trans hω
  · exact (not_le.mp (show ¬ P.real {ω | sInf S-t < f ω} ≤ 1/2 from
      notMem_of_lt_csInf (sub_lt_self _ ht') hb)).le

end TetrominoDeposition.Ages.Diagram
