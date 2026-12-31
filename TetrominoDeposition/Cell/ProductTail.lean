/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.ProductSamples
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℝ} {m : ℕ} {F : Ω → Gains m} {a θ : ℝ}

/-- A different product vector may be used for each m. -/
lemma sample_tail (hz : AEMeasurable Z P)
    (hi : Integrable (fun ω => Real.exp (θ * Z ω)) P)
    (ht : θ ≤ 0) (h : HasLaw F (draws m (P.map Z)) P) (a : ℝ) :
    P.real {ω | (∑ i, F ω i) ≤ (m : ℝ)*a} ≤
      Real.exp (- (θ*a - cgf Z P θ) * m) := by
  let S := ∑ i, samples F i
  have e : mgf S P θ = mgf Z P θ ^ m := sample_mgf hz h θ
  have hp := mgf_pos hi
  have hs : Integrable (fun ω => Real.exp (θ * S ω)) P := by
    by_contra hh
    have hzero : mgf S P θ = 0 := integral_undef hh
    exact (pow_pos hp m).ne' (e.symm.trans hzero)
  have hb := measure_le_le_exp_mul_mgf (m*a) ht hs
  rw [e,← Real.exp_log hp,← Real.exp_natCast_mul,← Real.exp_add] at hb
  have hS : S = fun ω => ∑ i, F ω i := by funext ω; simp [S,samples]
  rw [hS] at hb
  refine hb.trans_eq (congrArg Real.exp ?_)
  unfold cgf
  ring

lemma product_lower (hz : AEMeasurable Z P)
    (hi : ∀ θ : ℝ, Integrable (fun ω => Real.exp (θ * Z ω)) P)
    (ha : a < ∫ ω, Z ω ∂P) :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) (F : Ω → Gains m), HasLaw F (draws m (P.map Z)) P →
      P.real {ω | (∑ i, F ω i) ≤ (m : ℝ)*a} ≤ Real.exp (-d * m) := by
  obtain ⟨θ,hθ,h⟩ := lower_slope hi ha
  exact ⟨_,sub_pos.mpr h,fun _ _ he => sample_tail hz (hi θ) hθ.le he a⟩

end TetrominoDeposition.Cell
