/-
Le Chen. T:sh-order, I15a. The book field, spatial translation and increment moments.
Book, Chapter 20. The moment argument adapts Sh/FlatComparison/Shift.lean (SQ2 M1).
-/
module

public import TetrominoDeposition.Sh.UprightFlatMixedTarget
public import TetrominoDeposition.Sh.Bar
public import TetrominoDeposition.Bar.RouteProof
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.SpatialOscillationTarget
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.FlatSubtraction

open Graphical Cell
open Shells.Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

def prof (N : Ω → Counts) (H : Time) (ω : Ω) (i : ℤ) : ℝ := field N H 0 i ω

def scaled (N : Ω → Counts) (H : Time) (ω : Ω) (i : ℤ) : ℝ :=
  scoreFromZero N (fun _ => Bar.edgeMarks) .output 0 i H ω / 4

/-- B1 divides the physical score by four. The bar conversion gives
the field with payments 1 and 3/4 simultaneously at all sites. -/
lemma to_book (hN : Clocks P N) (H : Time) : scaled N H =ᵐ[P] prof N H := by
  filter_upwards [search_event hN] with ω h
  funext i
  have e := (barConversion.2 _ h.1).2.2.2 h.2 i (initialWindow H) .output 0
  rw [mul_zero] at e
  exact e.symm

lemma stationarity (hN : Clocks P N) (T : Time) (t : ℤ) :
    IdentDistrib (fun ω a => prof N T ω (a+t)) (prof N T) P P := by
  let f := fun X : ScoreField => fun i => (X i (initialWindow T) .output 0).1 / 4
  have hf : Measurable f :=
    Measurable.of_eval fun _ => measurable_id.eval.eval.eval.eval.fst.div_const _
  have h : IdentDistrib (fun ω a => scaled N T ω (a+t)) (scaled N T) P P :=
    (score_field_law (Bar.edgeInputs Ω P N hN) t).comp hf
  have e : (fun ω a => scaled N T ω (a+t)) =ᵐ[P] fun ω a => prof N T ω (a+t) :=
    (to_book hN T).mono fun ω h => funext fun a => congrFun h (a+t)
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst e).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd (to_book hN T)))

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

/-- The constants precede the clocks, horizon and center. -/
lemma spatial (h8 : FlatMoments.{u}) :
    ∃ K : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
      ∀ T : Time, 0 < T → SpatialMoments P (prof N T) K := by
  unfold FlatMoments at h8
  choose! K hk hm using h8
  refine ⟨fun p => K p ^ (p : ℝ), ?_⟩
  intro Ω _ P _ N hN T ht p hp y n hn
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h := (stationarity hN T y).comp
    (show Measurable (fun Z : Profile ℝ => Z n - Z 0) from
      (measurable_pi_apply _).sub (measurable_pi_apply _))
  change IdentDistrib (fun ω => prof N T ω (n+y) - prof N T ω (0+y))
    (fun ω => prof N T ω n - prof N T ω 0) P P at h
  simp only [add_comm (n : ℤ) y,zero_add] at h
  obtain ⟨hX,hb⟩ := hm p hp' Ω P N hN T ht n hn
  have hx := h.memLp_iff.mpr hX
  apply fromNorm (lt_of_lt_of_le zero_lt_one hp') (hk _ hp').le (Real.sqrt_nonneg _) hx
  rw [← toReal_eLpNorm,h.eLpNorm_eq,toReal_eLpNorm]
  exact hb

end TetrominoDeposition.Sh.Upright.FlatSubtraction
