/-
Le Chen. Exponential comparison for independent minima on fresh panels. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Miss
public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B rate k c : ℝ} {L : Fin n → Ω → ℝ}

lemma panel_moment (hB : 0 < B) (hr : 0 < rate) (hc : (1+rate)*c = k)
    (hm : ∀ i, Measurable (L i)) (hi : iIndepFun L P)
    (he : ∀ i, Integrable (fun X => Real.exp (-rate*L i X/B)) P ∧
      (∫ X, Real.exp (-rate*L i X/B) ∂P) ≤ Real.exp (-k)) :
    P.real {X | ∑ i, L i X ≤ c*n*B} ≤ Real.exp (-c*n) := by
  let t := -rate/B
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hB.le
  have hs (i : Fin n) : 0 < mgf (L i) P t ∧ mgf (L i) P t ≤ Real.exp (-k) := by
    have h (X : Ω) : t * L i X = -rate * L i X / B := div_mul_eq_mul_div _ _ _
    constructor
    · apply mgf_pos
      simp_rw [h]
      exact (he i).1
    · simp only [mgf,h]
      exact (he i).2
  have hx := hi.mgf_sum₀ (t := t) (fun i => (hm i).aemeasurable) Finset.univ
  have hp : 0 < mgf (∑ i, L i) P t := hx.symm ▸ Finset.prod_pos fun i _ => (hs i).1
  refine (measureReal_mono ?_).trans
    ((measure_le_le_exp_mul_mgf (c*n*B) ht (mgf_pos_iff.mp hp)).trans ?_)
  · intro X hX
    rw [mem_ofPred_eq,Finset.sum_apply]
    exact hX
  rw [hx]
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg)
    (fun i _ => (hs i).2)) (Real.exp_pos _).le).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_natCast_mul,
    ← Real.exp_add,← hc]
  congr 1
  have ht' : t*B = -rate := div_mul_cancel₀ _ hB.ne'
  rw [show -t*(c*n*B) = -(t*B)*(c*n) by ring,ht']
  ring

end TetrominoDeposition.Shells.Selected
