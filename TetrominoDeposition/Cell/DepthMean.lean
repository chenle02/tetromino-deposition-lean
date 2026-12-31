/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.DepthExponential

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {e : Ω → ℕ → Prop} {D : Ω → ℕ} {a : ℝ}

/-- The tangent inequality at the desired bound suffices for the mean. -/
lemma mean_of_exponential (hm : AEMeasurable D P)
    (hi : Integrable (fun ω => Real.exp (D ω : ℝ)) P)
    (hb : (∫ ω, Real.exp (D ω : ℝ) ∂P) ≤ Real.exp a) :
    Integrable (fun ω => (D ω : ℝ)) P ∧ (∫ ω, (D ω : ℝ) ∂P) ≤ a := by
  have hd : Integrable (fun ω => (D ω : ℝ)) P := by
    refine hi.mono' ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp_aemeasurable
      hm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have le : (∫ ω, ((D ω : ℝ) - a) + 1 ∂P) ≤
      ∫ ω, Real.exp (D ω : ℝ) / Real.exp a ∂P := by
    refine integral_mono ((hd.sub (integrable_const _)).add (integrable_const _))
      (hi.div_const _) fun ω => ?_
    rw [← Real.exp_sub]
    exact Real.add_one_le_exp _
  have hf : Integrable (fun ω => (D ω : ℝ) - a) P := hd.sub (integrable_const a)
  rw [integral_add hf (integrable_const (1 : ℝ)),
    integral_sub hd (integrable_const a),integral_const,integral_const,probReal_univ,
    one_smul,one_smul,integral_div] at le
  have he := le.trans ((div_le_one (Real.exp_pos a)).mpr hb)
  exact ⟨hd,sub_nonpos.mp (le_of_add_le_add_right (he.trans_eq (zero_add _).symm))⟩

theorem depth_law (zero : ∀ ω, e ω 0)
    (h : ∀ k, NullMeasurableSet {ω | e ω k} P ∧
      P.real {ω | e ω k} ≤ a ^ k / k.factorial) : DepthLaw P e a := by
  have hm := extent_ae fun k => (h k).1
  have he := depth_exponential hm (atom_bound zero (fun k => (h k).2) hm (fun _ => rfl))
  have h1 := he 1
  simp only [one_mul] at h1
  obtain ⟨hi,hb⟩ := mean_of_exponential hm h1.1 h1.2
  exact ⟨h,hm,hi,hb,he⟩

end TetrominoDeposition.Cell
