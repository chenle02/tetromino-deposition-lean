/-
Le Chen. General jars. Adapt Cell.JoinRadius, SecondBlock, JoinMoment and DoublingExp to a general marked record.
-/
module

public import TetrominoDeposition.Sh.Speed.MomentTarget
public import TetrominoDeposition.Cell.DyadicLimit
public import TetrominoDeposition.Cell.TwoTails

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ t : ℝ}

variable {D : ℝ}

/-- The supplied exponential estimate at one realization and slope. -/
def MomentAt (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (u D : ℝ) :=
  ∀ (z : ℤ) (t : Time) (θ : ℝ), |θ| ≤ 1/(2*D) →
    let X := scoreFromZero N M .output u z t
    let Y := fun ω => Real.exp (θ * (X ω - ∫ η, X η ∂P))
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ Real.exp (D ^ 2 * θ ^ 2 * t)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma jar_joinRadius_meas (h : Inputs μ P N M) (z : ℤ) (t : Time) :
    Measurable (joinRadius N M z t) :=
  (inputRadius_meas _ _).comp ((resume_meas t).comp (record_meas h))

lemma jar_joinRadius_mean (h : Inputs μ P N M) (z : ℤ) (t : Time) :
    let R := fun ω => (joinRadius N M z t ω:ℝ)
    Integrable R P ∧ (∫ ω, R ω ∂P) ≤ 96 * Real.exp 1 * t := by
  have hh := (split_records h t).2.comp
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((inputRadius_meas (initialWindow t) z).comp measurable_fst))
  obtain ⟨hi,he⟩ := radius_mean h (initialWindow t) z
  simp only [initialWindow,NNReal.coe_zero,sub_zero] at he
  exact ⟨hh.integrable_iff.mpr hi,hh.integral_eq.trans_le he⟩

lemma jar_joinRadius_indep (h : Inputs μ P N M) (z : ℤ) (u : ℝ) (t : Time) :
    IndepFun (joinRadius N M z t) (incomingField N M u t) P := by
  have hi := (split_records h t).1.symm.comp measurable_fst
    ((sampleProfile_meas u (t:ℝ)).comp measurable_snd)
  have he : (sampleProfile u (t:ℝ) ∘ Prod.snd) ∘ pastRecord t ∘
      sampleRecord N M = incomingField N M u t := by
    funext ω i
    simp only [comp_apply, sampleProfile, pastRecord, sampleRecord, past_score, Real.toNNReal_coe]
    rfl
  rw [he] at hi
  exact hi.comp (inputRadius_meas _ _) measurable_id

lemma jar_secondScore_law (h : Inputs μ P N M) (u : ℝ) (z : ℤ) (t : Time) :
    IdentDistrib (secondScore N M u z t)
      (scoreFromZero N M .output u z t) P P :=
  (field_split h t).2.comp (observe_meas .output u t z).fst

lemma jar_gain_mean (h : Inputs μ P N M) (u : ℝ) (z : ℤ) (t : Time) :
    let m := cellMean P N M u z
    Integrable (joinedGain N M u z t) P ∧
      (∫ ω, joinedGain N M u z t ω ∂P) = m (t+t) - m t := by
  have hi := fromZero_int h .output u z
  have hh := jar_secondScore_law h u z t
  have hg := hh.integrable_iff.mpr (hi t)
  refine ⟨(hi (t+t)).sub hg,?_⟩
  unfold joinedGain
  rw [integral_sub (hi _) hg,hh.integral_eq]
  rfl

lemma jar_join_exp_integrable (h : Inputs μ P N M) (hθ : 0 ≤ θ)
    (u : ℝ) (z : ℤ) (t : Time) (m : ℝ) :
    Integrable (fun ω => Real.exp (θ * (joinedGain N M u z t ω - m))) P := by
  have hg := (jar_gain_mean h u z t).1
  have hi := score_exp_int h .output u z (t+t) θ
  refine (hi.div_const (Real.exp (θ*m))).mono'
    (Real.measurable_exp.comp_aemeasurable
      (((hg.sub (integrable_const m)).const_mul θ).aemeasurable)).aestronglyMeasurable ?_
  filter_upwards [search_event h.1] with ω hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_sub,Real.exp_le_exp,← mul_sub]
  have hh : 0 ≤ secondScore N M u z t ω := lineScore_nonneg hw.1 hw.2
  exact mul_le_mul_of_nonneg_left (by unfold joinedGain; linarith) hθ

omit [IsProbabilityMeasure μ] in
lemma jar_field_exp (h : Inputs μ P N M) (ha : MomentAt P N M u D)
    (hθ : |θ| ≤ 1/(2*D))
    (z j : ℤ) (t : Time) :
    let m := cellMean P N M u z t
    let X := fun ω => Real.exp (θ * (incomingField N M u t ω j - m))
    Integrable X P ∧ (∫ ω, X ω ∂P) ≤ Real.exp (D^2 * θ^2 * t) := by
  have he : cellMean P N M u z t = cellMean P N M u j t := by
    unfold cellMean
    rw [(same_score h .output u t z).integral_eq,
      (same_score h .output u t j).integral_eq]
  dsimp only
  rw [he]
  exact ha j t θ hθ

lemma jar_join_exp_mean (h : Inputs μ P N M) (ha : MomentAt P N M u D)
    (hθ : 0 ≤ θ) (hi : θ ≤ 1/(2*D))
    (z : ℤ) (t : Time) :
    let m := cellMean P N M u z t
    (∫ ω, Real.exp (θ * (joinedGain N M u z t ω - m)) ∂P) ≤
      (2*(96*Real.exp 1 * t)+1) * Real.exp (D^2 * θ^2 * t) := by
  intro m
  have hf (j : ℤ) := jar_field_exp h ha (show |θ| ≤ _ by rwa [abs_of_nonneg hθ]) z j t
  obtain ⟨hir,hr⟩ := jar_joinRadius_mean h z t
  refine random_box_exp (F:=incomingField N M u t) (X:=joinedGain N M u z t)
    (m:=m) (z:=z) hθ (Real.exp_pos _).le (fun j => (hf j).1) (fun j => (hf j).2)
    (jar_joinRadius_meas h _ _) hir hr (jar_joinRadius_indep h z u t)
    (jar_join_exp_integrable h hθ u z t m) ?_
  filter_upwards [search_event h.1] with ω hw
  obtain ⟨x,hx,hb⟩ := score_midpoint hw.1 hw.2 (M ω) t u z
  exact ⟨x,hx,sub_le_iff_le_add.mpr hb⟩

lemma jar_doubling_exp (h : Inputs μ P N M) (ha : MomentAt P N M u D)
    (hθ : 0 ≤ θ) (hi : θ ≤ 1/(2*D))
    (z : ℤ) (t : Time) :
    let m := cellMean P N M u z
    Real.exp (θ*(m (t+t)-2*m t)) ≤
      (2*(96*Real.exp 1 * t)+1) * Real.exp (D^2 * θ^2 * t) := by
  intro m
  obtain ⟨h₁,h₂⟩ := jar_gain_mean h u z t
  have hb := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
    ((h₁.sub (integrable_const (m t))).const_mul θ) (jar_join_exp_integrable h hθ u z t _)
  simp only [Pi.sub_apply,integral_const_mul,integral_sub h₁ (integrable_const _),h₂,
    integral_const,probReal_univ,one_smul] at hb
  rw [show m (t+t)-2*m t = m (t+t)-m t-m t by ring]
  exact hb.trans (jar_join_exp_mean h ha hθ hi z t)

end TetrominoDeposition.Sh.Speed
