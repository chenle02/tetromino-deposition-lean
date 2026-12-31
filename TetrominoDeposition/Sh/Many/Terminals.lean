/-
Le Chen. P:sh-chord A2, Chapter 20, prescribed sites and many terminals. Adapted from
Cell/DoubleEnvelope, ManyControl and PrescribedClosure. The usable-envelope test is at m+w and
the width uses the centred speed.
-/
module

public import TetrominoDeposition.Sh.Many.Outputs
public import TetrominoDeposition.Sh.Many.Cover

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Many

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r m b₀ ν g T V B C L : ℝ}

lemma high_bound [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (hk : H.K ∈ markUsable P N M m H a q)
    (t : Time) (hs : 1 ≤ (s:ℝ)) (hw : |w| < a) (he : 0 < e) (y : ℤ) :
    let v := centred (velocity P N M) m
    P.real (high N M m v t s w e y) ≤ (envelope H v a w s e/e)^q := by
  intro v
  have hm : MeasurableSet {z : ℝ | e < |z - (s:ℝ)*v w|} :=
    measurableSet_lt measurable_const (show Measurable (fun z : ℝ => |z - (s:ℝ)*v w|) by fun_prop)
  have h := congrArg ENNReal.toReal ((Track.later_law hc t s y (m+w)).measure_mem_eq hm)
  have hb : P.real {ω | e < |markError P N M m s w y ω|} ≤ (envelope H v a w s e/e)^q :=
    hk.2 s hs w hw y e he
  refine le_trans (measureReal_mono ?_) (h.trans_le hb)
  intro ω hω
  have hh : (s:ℝ)*v w+e < lineScore (N ω) (M ω) y (spanWindow t s) .output (m+w) := hω
  change e < |laterValue (N ω) (M ω) t s y (m+w) - (s:ℝ)*v w|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  simp only [laterValue,laterScores,move_initial,scores]
  linarith only [hh]

lemma control [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hW : SlopeWidth) (hM : Margin (centred (velocity P N M) m) a ν g)
    (hH : H.Valid) (hr : H.τ+H.ε ≤ 1) (hq : 8 ≤ q)
    (hk : H.K ∈ markUsable P N M m H a q)
    (ht : 1 ≤ T) (hw : |w| < a) (hs : 1 ≤ (s:ℝ)) (he : a ≤ e)
    (t : Time) (X : ℝ) :
    let v := centred (velocity P N M) m
    let D := 4000*(pieceBound H v a w s e e)^q + T^(-10*q)
    (∀ x y : ℤ, tiltLoss v a s ((x:ℝ)-y) w ≤ e →
      P.real (rawMiss N M (t+s) s x y (bestValue v a s ((x:ℝ)-y)-54*e-m*((x:ℝ)-y))) ≤ D) →
    P.real (outputs N M t s (m+w) (fun z => (z:ℝ) ∈ Icc X (X+width v a s w e))
      ((s:ℝ)*v w+56*e)) ≤ (10000000*(envelope H v a w s e/e))^q + T^(-5*q) := by
  intro v D hlink
  have hp := ((abs_nonneg w).trans_lt hw).trans_le he
  have hs' := zero_lt_one.trans_le hs
  have hv : ConvexOn ℝ univ v := Track.convex (speed_convex hc .output) m
  obtain ⟨y,F,hF⟩ := round_pair hv hW hM hw hs' he X
  have h₀ := envelope_nonneg hH hw hs' v e
  have hD : 0 ≤ D := by unfold D pieceBound; positivity
  refine le_trans (two_tests hc _ F y hD hF hlink ?_)
    (many_bill hH hr hq ht hw hs' hp v)
  intro i
  have h₂ : 1 ≤ ((s+s:Time):ℝ) := by rw [NNReal.coe_add]; linarith
  refine (high_bound hc hk t h₂ hw hp i).trans ?_
  refine Real.rpow_le_rpow (div_nonneg
    (envelope_nonneg hH hw (zero_lt_one.trans_le h₂) v e) hp.le) ?_ (by linarith)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (double_cost hH hv hW hM hw hs hp) hp.le

/-- L:power-many. Two deterministic extensions cover the whole interval. -/
lemma terminals.{u} (hW : SlopeWidth) (hP : MarkPrescribed.{u}) : MarkMany.{u} := by
  intro μ _ hμ Ω _ P _ N M hc m v a ν c q ha hc' hq hν hm
  filter_upwards [hP μ hμ Ω P N M hc m a ν c q ha hc' hq hν hm,
    eventually_ge_atTop (1:ℝ),tp_grows (by norm_num : (0:ℝ) < 480) a] with T h ht hT
  intro H hH hr hp hk t s w e hw hρ hs hu he he' X W F
  have hs' := (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 96/100)).trans hs
  have he₁ : a ≤ e := by
    rw [tp,show (480:ℝ)/1000 = 48/100 by norm_num] at hT
    exact hT.trans he
  refine ⟨outputs_meas hc t s (m+w) (fun z => (z:ℝ) ∈ Icc X (X+width v a s w e))
    ((s:ℝ)*v w+56*e),control hc hW hm hH hr hq hk ht hw hs' he₁ t X ?_⟩
  have hs₁ := (Real.rpow_le_rpow_of_exponent_le ht
    (by norm_num : (89:ℝ)/100 ≤ 96/100)).trans hs
  have he₂ := (Real.rpow_le_rpow_of_exponent_le ht
    (by norm_num : (44:ℝ)/100 ≤ 48/100)).trans he
  have he₃ := ha.le.trans he₁
  have hE := le_mul_of_one_le_left he₃ (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 5/1000))
  intro x y hxy
  have hh := (h H hH hr hp hk (t+s) s w e e hw hρ hs₁ (by linarith) he₂ he' he₃ he' hE x y hxy).2
  rw [as_raw] at hh
  exact hh

end TetrominoDeposition.Sh.Link.Many
