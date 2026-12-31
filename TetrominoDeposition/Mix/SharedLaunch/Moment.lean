/-
Le Chen. L:mix-a61: the free scores of E:mix-64 in the form that the
panels use. The maximum is read at every regular film, not only at almost every one: the
version of the search is exact there, and it agrees with the given one almost surely. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FreeScores.Reduce
public import TetrominoDeposition.Shells.Common.PanelScore
import TetrominoDeposition.Shells.Free.TailValue
import TetrominoDeposition.Shells.Free.TailLocal
import TetrominoDeposition.Shells.Free.TailBoxes
import TetrominoDeposition.Shells.Free.WordExact
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.SharedLaunch

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Common
open FreeScores (flat speed₀)

universe v

/-- E:mix-64, with the maximum attained at every regular film with a finite search. -/
theorem uniform_moment (h : UniformFreeScores.{v}) : ∃ rate c F s₀ : ℝ,
    0 < rate ∧ 0 < c ∧ 0 < F ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₀ ≤ s → IsScale X s A →
      ∀ (a : ℝ) (z i j : ℤ), ∃ Z : AxisZ → ℝ, Measurable Z ∧
        (Diameter.Region.mk a (a + s / X.α) univ).Local Z ∧ (∀ Y, 0 ≤ Z Y) ∧
        (∀ Y, RegularAxis Y → FiniteSearch Y →
          Free.Moment (flat A) (speed₀ X) (rate * X.d) a (s / X.α) z i j Y (Z Y)) ∧
        Integrable Z (filmLaw X) ∧
        ∫ Y, Z Y ∂filmLaw X ≤ F * Real.exp (-c * |(i:ℝ) - j|) := by
  obtain ⟨rate,c,F,s₀,hrate,hc,hF,hs₀,h⟩ := h
  refine ⟨rate,c,F,s₀,hrate,hc,hF,hs₀,fun S _ X s A hs hA a z i j => ?_⟩
  obtain ⟨V,hVm,-,-,hV,hVi,hVb⟩ := h S X s A hs hA a z i j
  have hA₀ : 0 < A := zero_lt_one.trans_le hA.1
  have ht : 0 < s / X.α := div_pos (zero_lt_one.trans_le (hs₀.trans hs)) X.pos
  have hv := FreeScores.speed_nonneg X
  have hr : 0 < rate * X.d := mul_pos hrate X.d_pos
  have hcut : ∀ Y, RegularAxis Y → Cutting Y := fun Y hY => (lineInput.{v}.2.1 Y hY).1
  let Z : AxisZ → ℝ := fun Y =>
    (Free.Tail.clipped (flat A) (speed₀ X) (rate * X.d) a (s / X.α) z i j univ Y).toReal
  have hZm : Measurable Z := (Free.Tail.clipped_meas ..).ennreal_toReal
  have hZ : ∀ Y, RegularAxis Y → FiniteSearch Y →
      Free.Moment (flat A) (speed₀ X) (rate * X.d) a (s / X.α) z i j Y (Z Y) := by
    intro Y hY hf
    obtain ⟨w,hw,he,hb⟩ := Free.value_exact (S := flat A) (a := a) (z := z) (i := i) (j := j)
      hY (hcut _ hY) hf hv hr ht hA₀
    change Free.Moment _ _ _ _ _ _ _ _ _ (ENNReal.toReal _)
    rw [Free.Tail.clipped_value (S := flat A) hY (hcut _ hY) hv hr ht hA₀,he,ENNReal.toReal_ofReal hw]
    exact hb
  have hpres := FreeScores.film_preserving X
  have hae : Z =ᵐ[filmLaw X] V := by
    change ∀ᵐ Y ∂(X.law.prod X.law).map (film X), Z Y = V Y
    rw [ae_map_iff hpres.measurable.aemeasurable (measurableSet_eq_fun hZm hVm)]
    filter_upwards [hV,FreeScores.film_regular X] with ω h1 h2
    have h3 := hZ _ h2.1 h2.2
    have e : (fun p : History => Real.exp (rate * (X.d * p.centered (speed₀ X) / A))) =
        fun p : History =>
          Real.exp (rate * X.d * (p.centered (speed₀ X) / (flat A).B (s / X.α))) := by
      funext p
      change _ = Real.exp (rate * X.d * (p.centered (speed₀ X) / A))
      congr 1
      ring
    rw [e] at h1
    exact h3.unique h1
  refine ⟨Z,hZm,fun Y Y' hy hy' hh => congrArg ENNReal.toReal
    (Free.Tail.clipped_local (flat A) _ _ _ _ _ _ _ univ Y Y' hy hy' hh),
    fun _ => ENNReal.toReal_nonneg,hZ,(integrable_congr hae).2 hVi,?_⟩
  rw [integral_congr_ae hae,neg_mul]
  exact hVb

private lemma weighted {μ : Measure AxisZ} [IsProbabilityMeasure μ] {V : AxisZ → ℝ}
    {c C : ℝ} {i j : ℤ} (hc : 0 < c) (hn : ∀ X, 0 ≤ V X)
    (hi : Integrable V μ) (hb : (∫ X, V X ∂μ) ≤ C * Real.exp (-c * |(i:ℝ)-j|)) :
    let Z := fun X => Real.log (1 + Real.exp (c * stepSize i j) * V X) / (4*c)
    Integrable (fun X => Real.exp (4*c*Z X)) μ ∧
      (∫ X, Real.exp (4*c*Z X) ∂μ) ≤ 1+C := by
  intro Z
  let K := Real.exp (c * stepSize i j)
  have he : (fun X => Real.exp (4*c*Z X)) = fun X => 1 + K * V X := by
    funext X
    dsimp only [Z]
    rw [mul_div_cancel₀ _ (show 4*c ≠ 0 by positivity),Real.exp_log]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.exp_pos _).le (hn _))
  rw [he]
  have hg := hi.const_mul K
  refine ⟨(integrable_const _).add hg,?_⟩
  rw [integral_add (integrable_const _) hg,integral_const,probReal_univ,
    one_smul,integral_const_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_)
  unfold stepSize
  rw [mul_left_comm,← Real.exp_add,abs_sub_comm,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]

lemma film_prob {S : Type v} [MeasurableSpace S] (X : Diagram S) :
    IsProbabilityMeasure (filmLaw X) := by
  have := X.prob
  exact (Measure.isProbabilityMeasure_map_iff
    (FreeScores.film_preserving X).measurable.aemeasurable).mpr inferInstance

/-- The errors of the panels of sticky duration s, with common constants. -/
theorem uniform_errors (h : UniformFreeScores.{v}) : ∃ rate c C s₀ : ℝ,
    0 < rate ∧ 0 < c ∧ 0 < C ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₀ ≤ s → IsScale X s A →
      ∀ (u : ℝ) (z : ℤ), Nonempty
        (Errors (filmLaw X) (flat A) (speed₀ X) (rate * X.d) c C u (s / X.α) z) := by
  obtain ⟨rate,c,F,s₀,hrate,hc,hF,hs₀,h⟩ := uniform_moment h
  refine ⟨rate,c,1+F,s₀,hrate,hc,by positivity,hs₀,fun S _ X s A hs hA u z => ?_⟩
  have := film_prob X
  choose V hV using fun (l : ℕ) (i j : ℤ) => h S X s A hs hA (u + l*(s / X.α)) z i j
  let Z := fun l i j Y => Real.log (1 + Real.exp (c*stepSize i j)*V l i j Y)/(4*c)
  have hk (l i j Y) := mul_nonneg (Real.exp_pos (c*stepSize i j)).le ((hV l i j).2.2.1 Y)
  refine ⟨⟨Z,fun l i j Y => div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
      (hk l i j Y))) (by positivity),?_,?_,?_,?_⟩⟩
  · exact fun l i j => (measurable_const.add
      (measurable_const.mul (hV l i j).1)).log.div_const _
  · intro l i j Y Y' hy hy' he
    unfold Z
    rw [(hV l i j).2.1 Y Y' hy hy' he]
  · exact fun l i j => weighted hc (hV l i j).2.2.1
      (hV l i j).2.2.2.2.1 (hV l i j).2.2.2.2.2
  intro Y hy hf l i j p hp
  obtain ⟨_,hmax⟩ := (hV l i j).2.2.2.1 Y hy hf
  unfold Z
  rw [mul_div_cancel₀ _ (show 4*c ≠ 0 by positivity)]
  apply Real.exp_le_exp.mp
  rw [Real.exp_add,Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (hk l i j Y)),mul_comm]
  exact (mul_le_mul_of_nonneg_left (hmax (.inr ⟨p,hp,rfl⟩)) (Real.exp_pos _).le).trans
    (le_add_of_nonneg_left zero_le_one)

end TetrominoDeposition.Mix.SharedLaunch
