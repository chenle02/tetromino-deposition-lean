/-
Le Chen. Lower bounds on a marked window, including winding paths. Book L:rc-early, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Positive
public import TetrominoDeposition.Ring.EarlyLower.Covariance
public import TetrominoDeposition.Ring.EarlyLower.Spatial
public import TetrominoDeposition.Ring.ConditionalReturn.Interval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

open Graphical Lift Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- Use the low event at zero for the column and one event per bin for
the mean. The common square-root constant works for both observables. -/
lemma window_bounds (hm : MarkedClocks α P N M) (hL : 3 ≤ L) (t u : Time)
    {b η h : ℝ} (hb : 0 < b) (hη : 0 < η) (hw : b^2 ≤ (L:ℝ)) :
    let H := fun ω => run (sliceWord L (N ω) (M ω) t u) 0
    (∀ x, MemLp (fun ω => H ω x) 4 P) →
    (∀ x, h+b ≤ ∫ ω, H ω x ∂P) →
    (∀ z : ℤ, ∃ E : Set Ω, MeasurableSet E ∧ η ≤ P.real E ∧
      ∀ ω ∈ E, ∀ x : ZMod L, |(x.val:ℝ) - z| ≤ 2*b^2 → H ω x ≤ h) →
    Measurable H ∧ MemLp (mean ∘ H) 4 P ∧
      Real.sqrt (η/2)*b ≤ Real.sqrt (variance (fun ω => H ω 0) P) ∧
      Real.sqrt (η/2)*b^2 / Real.sqrt (L:ℝ) ≤ Real.sqrt (variance (mean ∘ H) P) := by
  intro H hx hmean he
  have mh : Measurable H :=
    (measurable_of_countable (fun w : List (Letter L) => run w 0)).comp (slice_meas L hm t u)
  have hx₂ (x) : MemLp (fun ω => H ω x) 2 P := (hx x).mono_exponent (by norm_num)
  refine ⟨mh,?_,?_,?_⟩
  · have hsum := memLp_finsetSum Finset.univ (f := fun x ω => H ω x) (fun x _ => hx x)
    simpa only [comp_def,mean,div_eq_mul_inv] using hsum.mul_const (L:ℝ)⁻¹
  · obtain ⟨E,me,hp,hd⟩ := he 0
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_right (half_le_self hη.le) (sq_nonneg b)).trans
      (variance_of_drop (hx₂ 0) me hp hb.le ?_)
    intro ω hω
    have hzero : |(((0 : ZMod L).val):ℝ) - (↑(0:ℤ):ℝ)| ≤ 2*b^2 := by
      simp only [ZMod.val_zero,Nat.cast_zero,Int.cast_zero,sub_zero,abs_zero]
      positivity
    exact (add_le_add_left (hd ω hω 0 hzero) b).trans (hmean 0)
  · have hn (x : ZMod L) (ω : Ω) : 0 ≤ H ω x :=
      run_grows (window_fits hL (N ω) (M ω) t u) 0 x
    have hc (x y : ZMod L) : 0 ≤ covariance (fun ω => H ω x) (fun ω => H ω y) P :=
      covariance_of_tails mh.eval mh.eval (hn x) (hn y) (hx₂ x) (hx₂ y)
        (tail_pair hm hL t u x y)
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (Nat.cast_nonneg L),
      ← pow_mul]
    exact spatial_variance (H := H) hb hη hw hx₂ hmean hc he

end TetrominoDeposition.Ring.Early
