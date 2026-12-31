/- Le Chen. Square M1, P:sh-mixed. Book, Chapter 20. -/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import TetrominoDeposition.Sh.FlatComparison.Scores
public import TetrominoDeposition.Sh.AnchorTarget
public import TetrominoDeposition.Cell.SpatialOscillationTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.FlatComparison
open Graphical Shells Anchor Cuts Gaussian
open Shells.Variables (Scales)
universe u

open Cell

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma stationarity (law : AnchorLaws.{u}) (hN : Clocks P N) (T : Time) (t : ℤ) :
    IdentDistrib (fun ω a => field N T ω (a+t)) (field N T) P P := by
  have h := (law 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hN).1 t
  let f := fun X : AnchorField => fun i => (X i (initialWindow T)).2 .output 0
  have hf : Measurable f := by
    unfold f
    exact Measurable.of_eval fun _ => measurable_id.eval.eval.snd.eval.eval
  exact h.comp hf

lemma fromNorm {X : Ω → ℝ} {q C R : ℝ} (hq : 0 < q) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hm : MemLp X (ENNReal.ofReal q) P) (hb : lpNorm X (ENNReal.ofReal q) P ≤ C*R) :
    Endgame.Moment P X q (C^q) R := by
  have hi := hm.integrable_norm_rpow'
  have ha := hm.aestronglyMeasurable
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top ha] at hb
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] at hi hb
  refine ⟨ha.aemeasurable,hi,?_⟩
  have h := Real.rpow_le_rpow (by positivity) hb hq.le
  rw [Real.rpow_inv_rpow (by positivity) hq.ne',Real.mul_rpow hc hr] at h
  exact h

lemma spatial {K : ℝ → ℝ} (hk : ∀ q, 1 ≤ q → 0 < K q)
    (law : AnchorLaws.{u}) (hN : Clocks P N) (T : Time)
    (hm : ∀ q : ℝ, 1 ≤ q → ∀ n : ℕ, 1 ≤ n →
      let X := fun ω => field N T ω n - field N T ω 0
      MemLp X (ENNReal.ofReal q) P ∧ lpNorm X (ENNReal.ofReal q) P ≤ K q * √(n : ℝ)) :
    SpatialMoments P (field N T) (fun p => K p ^ (p : ℝ)) := by
  intro p hp y n hn
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h := (stationarity law hN T y).comp
    (show Measurable (fun Z : Profile ℝ => Z n - Z 0) from
      (measurable_pi_apply _).sub (measurable_pi_apply _))
  change IdentDistrib (fun ω => field N T ω (n+y) - field N T ω (0+y))
    (fun ω => field N T ω n - field N T ω 0) P P at h
  simp only [add_comm (n : ℤ) y,zero_add] at h
  obtain ⟨hX,hb⟩ := hm p hp' n hn
  have hx := h.memLp_iff.mpr hX
  apply fromNorm (lt_of_lt_of_le zero_lt_one hp') (hk _ hp').le (Real.sqrt_nonneg _) hx
  rw [← toReal_eLpNorm,h.eLpNorm_eq,toReal_eLpNorm]
  exact hb

end TetrominoDeposition.Sh.FlatComparison
