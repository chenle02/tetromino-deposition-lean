/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.PatternIntegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

variable {M : Ω → Marks} {a b : Time}

lemma multiple_bound (h : Inputs (cellLaw α) P N M) (K : Finset ℤ) (a b : Time) :
    P.real (afterRecord N M b ⁻¹' multipleSet K a) ≤ (K.card * (a:ℝ)) ^ 2 := by
  rw [multiple_mass h,voidProb,neg_mul]
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((K.card:ℝ) * a)))
    (show 0 ≤ 1 + K.card * (a:ℝ) by positivity)
  linarith

lemma profile_indep (h : MarkedClocks α P N B) (u t : ℝ) :
    IndepFun (afterRecord N (marks ∘ B) t.toNNReal) (scoreProfile N B u t) P := by
  have e := (split_records (cell_inputs h) t.toNNReal).1.symm.comp
    measurable_fst ((sampleProfile_meas u t).comp measurable_snd)
  have he : (sampleProfile u t ∘ Prod.snd) ∘ pastRecord t.toNNReal ∘
      sampleRecord N (marks ∘ B) = scoreProfile N B u t := by
    funext ω i
    simp only [comp_apply,sampleProfile,pastRecord,sampleRecord,past_score]
    rfl
  rw [he] at e
  exact e

lemma observation_factor {G : Profile ℝ → ℝ} (hg : LocalTest A G)
    (h : MarkedClocks α P N B) {D : Set Catalogue} (hd : MeasurableSet D) (u t : ℝ) :
    let S := afterRecord N (marks ∘ B) t.toNNReal ⁻¹' D
    (∫ ω in S, G (scoreProfile N B u t ω) ∂P) =
      P.real S * readMean P N B u G t := by
  let R := afterRecord N (marks ∘ B) t.toNNReal
  let Z := (R ⁻¹' D).indicator fun _ => (1:ℝ)
  let Y := G ∘ scoreProfile N B u t
  have hz := hd.preimage (after_meas (cell_inputs h) t.toNNReal)
  have hz' : Integrable Z P := (integrable_const _).indicator hz
  have hZ : D.indicator (fun _ => (1:ℝ)) ∘ R = Z := by
    funext ω
    by_cases hx : R ω ∈ D <;> simp [Z,hx]
  have hi : IndepFun Z Y P := by
    rw [← hZ]
    exact (profile_indep h u t).comp (measurable_const.indicator hd) hg.measurable
  have he (ω) : Z ω * Y ω = (R ⁻¹' D).indicator Y ω := by
    by_cases hx : R ω ∈ D <;> simp [Z,hx]
  have e := hi.integral_fun_mul_eq_mul_integral hz'.aestronglyMeasurable
    (hg.integrable h u t).aestronglyMeasurable
  simp only [he] at e
  unfold Z at e
  rw [integral_indicator hz,integral_indicator hz,setIntegral_const,smul_eq_mul,mul_one] at e
  exact e

end TetrominoDeposition.Cell
