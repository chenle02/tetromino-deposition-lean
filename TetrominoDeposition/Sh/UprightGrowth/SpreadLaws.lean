/-
Le Chen. I1. Book, Chapter 20. Adapted for move reward 3/4 from Sh/SpreadLaws.
-/
module
public import TetrominoDeposition.Sh.UprightGrowth.MoveHinge

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace TetrominoDeposition.Sh.Upright.Growth

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {t : Time} {v : ℝ}

/-- Two scores of a field at the age t. -/
def twoScores (t : Time) (v : ℝ) (y z : ℤ) (X : AnchorField) : ℝ × ℝ :=
  ((X y (initialWindow t)).2 .output v, (X z (initialWindow t)).2 .output v)

lemma twoScores_meas (t : Time) (v : ℝ) (y z : ℤ) : Measurable (twoScores t v y z) := by
  unfold twoScores
  fun_prop

/-- Translation of a pair of outputs. -/
lemma pair_shift (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v : ℝ) (y z d : ℤ) :
    IdentDistrib (fun ω => (field N t v (y+d) ω, field N t v (z+d) ω))
      (fun ω => (field N t v y ω, field N t v z ω)) P P :=
  ((hA.2.2.2.2.1 (3/4) rate_mem Ω P N hN).1 d).comp (twoScores_meas t v y z)

/-- Reflection of a pair of outputs changes the sign of the slope. -/
lemma pair_reflect (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v : ℝ) (y z : ℤ) :
    IdentDistrib (fun ω => (field N t (-v) (-y) ω, field N t (-v) (-z) ω))
      (fun ω => (field N t v y ω, field N t v z ω)) P P :=
  (hA.2.2.2.2.1 (3/4) rate_mem Ω P N hN).2.2.1.comp (twoScores_meas t v y z)

lemma mean_neg (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v : ℝ) :
    mean P N t (-v) = mean P N t v := by
  simpa [mean, Function.comp_def] using
    ((pair_reflect hA hN t v 0 0).comp measurable_fst).integral_eq

lemma mad_neg (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v : ℝ) :
    mad P N t (-v) = mad P N t v := by
  have k := ((pair_reflect hA hN t v 0 0).comp
    (show Measurable fun p : ℝ × ℝ => |p.1 - mean P N t v| by fun_prop)).integral_eq
  simpa [mad, mean_neg hA hN, Function.comp_def] using k

lemma spread_neg (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v : ℝ) (n : ℕ) :
    Growth.spread P N t (-v) n = Growth.spread P N t v n := by
  have m : Measurable fun p : ℝ × ℝ => |p.1 - p.2| := by fun_prop
  have k := ((pair_reflect hA hN t v 0 (-n)).comp m).integral_eq
  have l := ((pair_shift hA hN t v 0 (-n) n).comp m).integral_eq
  simp only [Function.comp_def, neg_zero, neg_neg, zero_add, neg_add_cancel] at k l
  unfold Growth.spread
  rw [k, ← l]
  simp only [abs_sub_comm]

/-- J ≤ 2L, since both outputs have one law. -/
lemma spread_le_mad (hA : AnchorLayer.{u}) (hN : Clocks P N) (t : Time) (v : ℝ) (n : ℕ) :
    Growth.spread P N t v n ≤ 2 * mad P N t v := by
  set m := mean P N t v
  have k := ((pair_shift hA hN t v 0 0 n).comp
    (show Measurable fun p : ℝ × ℝ => |p.1 - m| by fun_prop)).integral_eq
  simp only [Function.comp_def, zero_add] at k
  have i0 := ((field_int hN t v 0).sub (integrable_const m)).abs
  have i1 := ((field_int hN t v n).sub (integrable_const m)).abs
  have q := integral_mono ((field_int hN t v 0).sub (field_int hN t v n)).abs (i0.add i1)
    (fun ω => by
      have := abs_sub_le (field N t v 0 ω) m (field N t v n ω)
      simp only [Pi.sub_apply, Pi.add_apply] at *
      rwa [abs_sub_comm m] at this)
  refine q.trans (le_of_eq ?_)
  simp only [Pi.add_apply, Pi.sub_apply] at *
  rw [integral_add i0 i1, k, two_mul]
  rfl

omit [IsProbabilityMeasure P] in
-- From Sh/AnchorSpeed at the same pin.
lemma no_ring {a : Time}(hN : Clocks P N) (hat : a ≤ t) (i : ℤ) :
    P.real {ω | N ω i t - N ω i a = 0} = Real.exp (-((t:ℝ) - a)) := by
  let f := fun ω => N ω i t - N ω i a
  have hm : Measurable f := hN.1.eval.eval.sub hN.1.eval.eval
  change (P (f ⁻¹' {0})).toReal = _
  rw [← Measure.map_apply hm (measurableSet_singleton _), ← measureReal_def,
    show P.map f = _ from (hN.2.2.2.2 i a t hat).map_eq, poissonMeasure_real_singleton,
    NNReal.coe_sub hat]
  simp

omit [IsProbabilityMeasure P] in
/-- A ring at one site and none at another in a common window. -/
lemma ring_and_quiet (hN : Clocks P N) {a t : Time} (hat : a ≤ t) {i j : ℤ} (hij : i ≠ j) :
    P.real {ω | N ω i a < N ω i t ∧ N ω j t - N ω j a = 0} =
      (1 - Real.exp (-((t:ℝ) - a))) * Real.exp (-((t:ℝ) - a)) := by
  have : IsProbabilityMeasure P :=
    (hN.2.2.2.2 0 0 0 le_rfl).isProbabilityMeasure_iff.mpr inferInstance
  have m : Measurable fun f : Time → ℕ => f t - f a := by fun_prop
  have ind := ((hN.2.2.1.indepFun hij).comp m m).measure_inter_preimage_eq_mul {0}ᶜ {0}
    (measurableSet_singleton 0).compl (measurableSet_singleton 0)
  have mi (k : ℤ) : Measurable fun ω => N ω k t - N ω k a := hN.1.eval.eval.sub hN.1.eval.eval
  have e : {ω | N ω i a < N ω i t ∧ N ω j t - N ω j a = 0} =
      ((fun f : Time → ℕ => f t - f a) ∘ fun ω => N ω i) ⁻¹' {0}ᶜ ∩
        ((fun f : Time → ℕ => f t - f a) ∘ fun ω => N ω j) ⁻¹' {0} := by
    ext ω
    simp [Nat.sub_eq_zero_iff_le]
  have c : P.real (((fun f : Time → ℕ => f t - f a) ∘ fun ω => N ω i) ⁻¹' {0}ᶜ) =
      1 - Real.exp (-((t:ℝ) - a)) := by
    rw [← no_ring hN hat i]
    exact probReal_compl_eq_one_sub (mi i (measurableSet_singleton 0))
  rw [e, measureReal_def, ind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, c]
  congr 1
  exact no_ring hN hat j

end TetrominoDeposition.Sh.Upright.Growth
