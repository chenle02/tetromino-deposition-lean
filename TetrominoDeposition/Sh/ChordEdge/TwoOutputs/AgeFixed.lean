/-
Le Chen. B4, the spatial estimate at one fixed age. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.AgeMean
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical Cell Trial

variable {μ : Measure Mark} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}
  {s r T v C : ℝ}

lemma age_loss (hc : Inputs μ P N B) (r v : ℝ) (a : Time) :
    IdentDistrib (loss (chordTime μ r) (r*v) ∘ resumeAt a ∘ recordOf N B)
      (Y μ N B v r) P P := by
  have h := (cut_inputs hc a).2.comp (loss_meas (chordTime μ r) (r*v))
  refine h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_)
  filter_upwards [search_event hc.1] with ω hω
  simp only [Function.comp_apply,loss,Trial.flat,recordOf,scores_eq hω.1 hω.2]
  rfl

lemma loss_bound (hs : Sizes μ P N B v) (hr : 1 ≤ r) (hT : r ≤ T) :
    Integrable (Y μ N B v r) P ∧
      (∫ ω, Y μ N B v r ω ∂P) ≤ scale μ P N B v T r := by
  obtain ⟨-,hy,-,hbound,-⟩ := (hs T (hr.trans hT)).2 r ⟨hr,hT⟩
  have hi := hy.integrable (by norm_num)
  refine ⟨hi,le_trans ?_ ((le_max_right _ _).trans hbound)⟩
  have hp : eLpNorm (Y μ N B v r) 1 P ≤ eLpNorm (Y μ N B v r) 80 P :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  refine le_trans ?_ (ENNReal.toReal_mono hy.eLpNorm_ne_top hp)
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
  exact integral_mono hi hi.norm fun _ => le_abs_self _

lemma age_time (hμ : 0 < chordClock μ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    chordTime μ (s+r) = chordTime μ s + chordTime μ r := by
  unfold chordTime
  rw [add_div,Real.toNNReal_add (div_nonneg hs hμ.le) (div_nonneg hr hμ.le)]

/-- For each fixed old age s the comparison is paid for by the increment
of the mean and the 80th norm of the fresh shortfall. -/
theorem age_fixed (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hs : Sizes μ P N B v)
    (hs₀ : 0 ≤ s) (hr : 1 ≤ r) (hT : r ≤ T) (hC : 0 < C) {i j : ℤ}
    (hi : AtLeast P (1-1/4) fun ω => ∃ q : ℤ,
      passage (N ω) (B ω) 0 (chordTime μ r) i 0 = ↑q ∧ r*v-C*scale μ P N B v T r ≤ q)
    (hj : AtLeast P (1-1/4) fun ω => ∃ q : ℤ,
      passage (N ω) (B ω) 0 (chordTime μ r) j 0 = ↑q ∧ r*v-C*scale μ P N B v T r ≤ q) :
    gap μ P N B s i j ≤
      4 * ((avg μ P N B (s+r) - avg μ P N B s) + ((1+C)*scale μ P N B v T r - r*v)) := by
  let a := chordTime μ s
  let t := chordTime μ r
  let M := scale μ P N B v T r
  let A := trial a t i j (r*v-C*M) ∘ cutPair a ∘ recordOf N B
  let D := loss t (r*v) ∘ resumeAt a ∘ recordOf N B
  let F := chordScore μ N B (s+r) 0 0
  have hM : 1 ≤ M := ((hs T (hr.trans hT)).2 r ⟨hr,hT⟩).2.2.1
  obtain ⟨hy,hy'⟩ := loss_bound hs hr hT
  have hd := age_loss hc r v a
  have hD : Integrable D P := hd.integrable_iff.mpr hy
  have hF : Integrable F P := age_int hc _ _
  have hh : ∀ᵐ ω ∂P, 0 ≤ A ω ∧ A ω ≤ F ω + D ω + C*M - r*v := by
    filter_upwards [search_event hc.1] with ω hω
    simp only [F,chordScore,age_time hμ hs₀ (zero_le_one.trans hr)]
    exact Trial.comparison (b := B ω) hω.1 hω.2 a t i j _ _
      (mul_nonneg hC.le (zero_le_one.trans hM))
  have h₁ : Integrable (fun ω => F ω + D ω) P := hF.add hD
  have h₂ : Integrable (fun ω => F ω + D ω + C*M) P := h₁.add (integrable_const _)
  have h₃ : Integrable (fun ω => F ω + D ω + C*M - r*v) P := h₂.sub (integrable_const _)
  have hA : Integrable A P := by
    refine h₃.mono' ((trial_meas a t i j _).comp ((cutPair_meas a).comp
      (record_meas hc))).aestronglyMeasurable ?_
    filter_upwards [hh] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg hω.1]
    exact hω.2
  have he := (Trial.lower hc s hi hj hA).trans (integral_mono_ae hA h₃ (hh.mono fun _ h => h.2))
  rw [integral_sub h₂ (integrable_const _),integral_add h₁ (integrable_const _),
    integral_add hF hD,integral_const,integral_const,probReal_univ,one_smul,one_smul] at he
  have h₄ : (∫ ω, D ω ∂P) ≤ M := hd.integral_eq.trans_le hy'
  change avg μ P N B s + gap μ P N B s i j / 4 ≤
    avg μ P N B (s+r) + (∫ ω, D ω ∂P) + C*M - r*v at he
  unfold M at he h₄
  linarith only [he,h₄]

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
