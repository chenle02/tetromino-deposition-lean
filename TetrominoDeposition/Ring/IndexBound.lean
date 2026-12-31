/-
Le Chen. The mean upper bound for an independent count. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.CountLower
public import TetrominoDeposition.Ring.ClockLimit
public import TetrominoDeposition.Cell.RandomIndexSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {Z : Ω → ℕ → Letter L}

/-- Condition only on the number of letters. Absolute values extend the
nonnegative heights off the common event on which all the letters fit. -/
lemma independent_index_upper (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    {R : Ω → ℕ} (mr : Measurable R) (hr : Integrable (fun ω => (R ω : ℝ)) P)
    (hi : IndepFun R Z P) (x : ZMod L)
    (hx : Integrable (fun ω => height (Z ω) (R ω) x) P) :
    (∫ ω, height (Z ω) (R ω) x ∂P) ≤ launchSpeed L μ * ∫ ω, (R ω : ℝ) ∂P := by
  let Y (n : ℕ) (ω : Ω) := |height (Z ω) n x|
  let C := fun n : ℕ => launchSpeed L μ * n
  obtain ⟨hv,hb,_⟩ := unit_speed ha h
  have hy (n : ℕ) : IndepFun R (Y n) P := by
    have hm : Measurable (fun z : ℕ → Letter L => height z n) :=
      (height_meas L).comp (measurable_const.prodMk measurable_id)
    exact hi.comp measurable_id (continuous_abs.measurable.comp (hm.eval (a := x)))
  have he (n : ℕ) : (∫ ω, Y n ω ∂P) ≤ C n := by
    refine (integral_congr_ae ?_).trans_le (hb n x)
    filter_upwards [h.fits_ae ha] with ω hw
    exact abs_of_nonneg (show 0 ≤ height (Z ω) n x from run_grows (hw n) 0 x)
  rw [← integral_const_mul]
  exact (integral_mono hx hx.abs fun ω => le_abs_self _).trans
    (Cell.random_index_sum (Y := Y) (C := C) hx.abs (fun _ => abs_nonneg _) mr hy
      (fun n => (prefix_integrable h n (fun p => p x)).abs) (fun _ _ => abs_nonneg _)
      (hr.const_mul _) (fun i => mul_nonneg hv (Nat.cast_nonneg _)) he
      (Eventually.of_forall fun _ => le_rfl))

lemma clock_ratio_upper (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    {N : Ω → Counts} (hn : Clocks P N) (hi : IndepFun (total ∘ (sites L ∘ N)) Z P)
    (x : ZMod L) (t : Time)
    (hx : Integrable (fun ω => height (Z ω) (total (sites L (N ω)) t) x) P) :
    (∫ ω, height (Z ω) (total (sites L (N ω)) t) x / t ∂P) ≤
      (L : ℝ) * launchSpeed L μ := by
  let R := fun ω => total (sites L (N ω)) t
  have mr : Measurable R := ((total_meas L).comp ((sites_meas L).comp hn.1)).eval
  have hl : HasLaw R (poissonMeasure (L*t)) P := total_law L hn t
  have hr := (poisson_memLp mr hl).integrable one_le_two
  have he : (∫ ω, (R ω : ℝ) ∂P) = (L : ℝ) * t := by
    have hs : HasLaw (fun ω => N ω 0 (L*t)) (poissonMeasure (L*t)) P :=
      ⟨hn.1.eval.eval.aemeasurable,Cell.total_law hn 0 (L*t)⟩
    have hd : IdentDistrib (fun ω => (R ω : ℝ)) (fun ω => (N ω 0 (L*t) : ℝ)) P P :=
      (hl.identDistrib hs).comp (measurable_of_countable (Nat.cast : ℕ → ℝ))
    rw [hd.integral_eq,Cell.total_mean hn 0 (L*t),NNReal.coe_mul,NNReal.coe_natCast]
  rw [integral_div]
  apply ratio_mean_le t.coe_nonneg (mul_nonneg (Nat.cast_nonneg _) (unit_speed ha h).1)
  refine (independent_index_upper ha h mr hr (hi.comp (measurable_pi_apply t) measurable_id)
    x hx).trans_eq ?_
  rw [he]
  ring

end TetrominoDeposition.Ring
