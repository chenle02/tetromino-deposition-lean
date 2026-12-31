/-
Le Chen. T:line-variance (c), L:jar-meeting. Book, Chapter 13. Integrate the conditional estimate
with ordinary shares.
-/
module

public import TetrominoDeposition.EveryJar.Meeting.Mass
public import TetrominoDeposition.EveryJar.Meeting.Chance

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical Cell Cell.Retention

namespace Reader

universe u

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Marks}
  {O : JarHistory} {t : Time} {δ : unitInterval} {B : ℝ}
  (R : Reader t)

lemma share_le (hi : Inputs μ P N M) (hr : JarRepeatReaders)
    (hp : JarParentPaths) (hg : good O.1) (d : ℕ) (y : ℤ)
    (hb : 0 ≤ B) (hs : (δ:ℝ) * t = gainRate * (1+B)) :
    ENNReal.ofReal (3/4) * share d (R.Z O) y ≤
      (if R.Z O y = 0 then {X | short μ t X}.indicator
        (fun _ => (1 : ℝ≥0∞)) (jarMove y O) else 0) +
      ∫⁻ q, R.win d B y (offer O N M q) ∂P.prod (coinLaw δ) := by
  by_cases hz : R.Z O y = 0
  · rw [ite_eq_left hz]
    by_cases hn : short μ t (jarMove y O)
    · rw [indicator_of_mem (show jarMove y O ∈ {X | short μ t X} from hn)]
      refine le_add_right ?_
      exact (mul_le_of_le_one_left bot_le (by norm_num)).trans (share_le_one _ _ _)
    refine le_add_left ?_
    let S := offer O N M ⁻¹' R.success B y
    have hS : MeasurableSet S := measurable_offer hi O (R.measurable_success hr B y)
    have he : (fun q => R.win d B y (offer O N M q)) =
        S.indicator (fun _ => share d (R.Z O) y) := by
      funext q
      by_cases h : q ∈ S
      · rw [win, indicator_of_mem (show offer O N M q ∈ _ from h), indicator_of_mem h]
        rfl
      · rw [win, indicator_of_notMem (show offer O N M q ∉ _ from h), indicator_of_notMem h]
    rw [he, lintegral_indicator_const hS, mul_comm]
    exact mul_le_mul_of_nonneg_left (R.success_prob hi hr hp hg y hn hb hs) (bot_le)
  rw [share_eq_zero _ _ _ hz, mul_zero]
  exact bot_le

lemma conditional_lower (hi : Inputs μ P N M) (hr : JarRepeatReaders)
    (hp : JarParentPaths) (hg : good O.1) (d : ℕ)
    (hb : 0 ≤ B) (hs : (δ:ℝ) * t = gainRate * (1+B)) :
    ENNReal.ofReal (3/4) * R.total d O ≤ R.mass {X | short μ t X} O +
      ∫⁻ q, R.wins d B (offer O N M q) ∂P.prod (coinLaw δ) := by
  have hm (i : ℤ) : AEMeasurable (fun q => R.win d B i (offer O N M q))
      (P.prod (coinLaw δ)) :=
    ((R.measurable_win hr d B i).comp (measurable_offer hi O)).aemeasurable
  simp only [total, mass, wins, ← ENNReal.tsum_mul_left]
  rw [lintegral_tsum hm, ← tsum_add]
  exact tsum_le_tsum fun y => R.share_le hi hr hp hg d y hb hs

lemma lower (hd : JarDescendantLaw.{u}) (hc : JarProposalLaw.{u}) (hr : JarRepeatReaders)
    (hp : JarParentPaths) (hi : Inputs μ P N M) (d : ℕ)
    (hb : 0 ≤ B) (hs : (δ:ℝ) * t = gainRate * (1+B)) :
    ENNReal.ofReal (3/4) *
      P {ω | jarAncestor (N ω) (M ω) true t 0 ≠ jarAncestor (N ω) (M ω) true t d} ≤
      P (shortFrequentTime μ N M t 0) +
      ∫⁻ p, R.wins d B (jarProposal (N p.1,M p.1) p.2) ∂P.prod (fieldLaw δ) := by
  have mt : Measurable (fun ω => R.total d (N ω,M ω)) := (R.measurable_total d).comp (hi.1.1.prodMk hi.2.1)
  have ms : Measurable (fun ω => R.mass {X | short μ t X} (N ω,M ω)) :=
    (R.measurable_mass (measurableSet_short μ t)).comp (hi.1.1.prodMk hi.2.1)
  have he : (∫⁻ ω, R.mass {X | short μ t X} (N ω,M ω) ∂P) =
      P (shortFrequentTime μ N M t 0) := R.mass_int hd hi (measurableSet_short μ t)
  rw [independent_draws hc hi δ (R.measurable_wins hr d B), ← R.total_int hd hi d,
    ← he, ← lintegral_const_mul _ mt, ← lintegral_add_left ms]
  apply lintegral_mono_ae
  filter_upwards [(depth_and_good hi.1).2] with ω hg
  exact R.conditional_lower hi hr hp (O := (N ω,M ω)) hg d hb hs

end Reader

end TetrominoDeposition.EveryJar.Meeting
