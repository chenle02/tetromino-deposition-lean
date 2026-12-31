/-
Le Chen. Exponential bounds for one translated displacement and its shortfall. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.ChoiceExp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma travel_exp_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {t b : ℝ} (hi : Integrable (fun ω => Real.exp (t*f ω)) P)
    (he : (∫ ω, Real.exp (t*f ω) ∂P) ≤ Real.exp (t*b)) :
    Integrable (fun ω => Real.exp (t*(f ω-b))) P ∧
    (∫ ω, Real.exp (t*(f ω-b)) ∂P) ≤ 1 := by
  simp only [mul_sub,Real.exp_sub]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  exact (div_le_one (Real.exp_pos _)).mpr he

lemma travel_exp_loss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {k K : ℝ} (hc : 0 < k) (hf : AEMeasurable f P)
    (hb : ∀ z : ℝ, 1 ≤ z → P.real {ω | z < f ω} ≤ K*Real.exp (-k*z)) :
    Integrable (fun ω => Real.exp (k/4*f ω)) P ∧
    (∫ ω, Real.exp (k/4*f ω) ∂P) ≤ choiceExpConstant k K 0 := by
  have hm : AEMeasurable (fun ω => max (f ω) 0) P := hf.max aemeasurable_const
  have ht (z : ℝ) (hz : 1 ≤ z) :
      P.real {ω | z < max (f ω) 0} ≤ K * Real.exp (-k*z) := by
    refine (measureReal_mono ?_).trans (hb z hz)
    exact fun _ h => lt_of_not_ge fun hn => (not_lt_of_ge (max_le hn (zero_le_one.trans hz))) h
  have hk : 0 ≤ k/4 := by positivity
  obtain ⟨hi,he⟩ := choice_exp_moment hm (Eventually.of_forall fun _ => le_max_right _ _)
    hc hk le_rfl ht 0
  simp only [pow_zero,one_mul] at hi he
  have hle (ω : Ω) : Real.exp (k/4*f ω) ≤ Real.exp (k/4*max (f ω) 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hk)
  have hi' : Integrable (fun ω => Real.exp (k/4*f ω)) P := by
    refine hi.mono' (hf.const_mul (k/4)).exp.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle ω
  exact ⟨hi',(integral_mono hi' hi hle).trans he⟩

lemma travel_exp {k K : ℝ} (hc : 0 < k) (hK : 0 < K) :
    ∃ t L : ℝ, 0 < t ∧ 0 < L ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u r D w : ℝ} {Z Y : Ω → ℤ} {q : Ω → ℝ},
      X.GoodStart k K u r D w Y → IdentDistrib Z Y X.law X.law → AEMeasurable q X.law →
      0 < w → 0 < D →
      (∀ z : ℝ, 1 ≤ z → X.law.real {ω | z*D < r*X.speed u-q ω} ≤ K*Real.exp (-k*z)) →
      ∀ σ : ℝ, |σ| = 1 →
      let m := ∫ ω, (Y ω:ℝ) ∂X.law
      let F := fun ω => Real.exp (t*(-σ*((Z ω:ℝ)-m)/w-k/8))
      let G := fun ω => Real.exp (k/4*((r*X.speed u-q ω)/D-L))
      Integrable F X.law ∧ (∫ ω, F ω ∂X.law) ≤ 1 ∧
        Integrable G X.law ∧ (∫ ω, G ω ∂X.law) ≤ 1 := by
  obtain ⟨t,ht,hd⟩ := choice_exp.{v} hc hK
  let L := choiceExpConstant k K 0 / (k/4)
  have hk : 0 < k/4 := by positivity
  refine ⟨t,L,ht,div_pos (choiceExpConstant_pos _ _ _) hk,?_⟩
  intro Ω _ X u r D w Z Y q hg hl hq hw hD hb σ hσ
  let m := ∫ ω, (Y ω:ℝ) ∂X.law
  let f (z : ℤ) := -σ*((z:ℝ)-m)/w
  have hi := hl.comp (measurable_of_countable fun z => Real.exp (t*f z))
  obtain ⟨hy,he⟩ := hd hg hw (-σ) (by rw [abs_neg,hσ])
  obtain ⟨h₁,h₂⟩ := travel_exp_shift (f := fun ω => f (Z ω)) (t := t) (b := k/8)
    (hi.integrable_iff.mpr hy) (hi.integral_eq.le.trans he)
  refine ⟨h₁,h₂,?_⟩
  let g (ω : Ω) := (r*X.speed u-q ω)/D
  have hm : AEMeasurable g X.law := (aemeasurable_const.sub hq).div_const D
  have hu (z : ℝ) (hz : 1 ≤ z) :
      X.law.real {ω | z < g ω} ≤ K * Real.exp (-k*z) :=
    (measureReal_mono (fun _ h => (lt_div_iff₀ hD).mp h)).trans (hb z hz)
  obtain ⟨hi',he'⟩ := travel_exp_loss hc hm hu
  refine travel_exp_shift hi' (he'.trans ?_)
  unfold L
  rw [mul_div_cancel₀ _ hk.ne']
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

end TetrominoDeposition.Ages.Diagram
