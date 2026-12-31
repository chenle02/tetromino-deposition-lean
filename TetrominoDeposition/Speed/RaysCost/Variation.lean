/-
Le Chen. Mean variation across a short integer interval at fixed age. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysCost.Windows
public import TetrominoDeposition.Speed.RaysCost.Maxima
public import TetrominoDeposition.Ages.PinnedInputDef
public import TetrominoDeposition.Speed.GradientMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u ν h T C c : ℝ}

def allowance (X : Diagram Ω) (u : ℝ) := max 1 (4 * X.speed u + 2 * |u|)

lemma allowance_pos (X : Diagram Ω) (u : ℝ) : 0 < allowance X u :=
  zero_lt_one.trans_le (le_max_left _ _)

lemma point_step (ht : 0 ≤ T) (hd : 0 < D X u T) (j : ℤ) :
    (∫ ω, |point X u T (j+1) ω - point X u T j ω| ∂X.law) ≤ allowance X u / D X u T := by
  have hm (i : ℤ) : Measurable (fun S : ℝ → ℝ → ℤ → ℝ => S T u i) :=
    measurable_id.eval.eval.eval
  have he := ((X.score_field_law lineInput 0 j).comp
    (continuous_abs.measurable.comp ((hm 1).sub (hm 0)))).integral_eq
  simp only [Function.comp_apply, Pi.sub_apply, zero_add, add_comm (1:ℤ) j] at he
  have hx (ω : Ω) : X.score 0 T u 1 ω - X.score 0 T u 0 ω = X.gradient 0 T u 0 ω - u := by
    simpa only [zero_add] using X.score_diff 0 T u 0 ω
  simp_rw [point, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hd]
  rw [integral_div,he]
  simp_rw [hx]
  exact div_le_div_of_nonneg_right
    ((gradientMoment Ω X u T ht).2.trans (le_max_right _ _)) hd.le

lemma peak_mean (ht : 0 ≤ T) (hd : 0 < D X u T) {a b : ℤ}
    (hab : (Finset.Icc a b).Nonempty) :
    (∫ ω, peak X u T 0 (Finset.Icc a b) hab ω ∂X.law) ≤
      (∫ ω, point X u T 0 ω ∂X.law) + ((b:ℝ)-a) * (allowance X u / D X u T) := by
  let V (j : ℤ) (ω : Ω) := |point X u T (j+1) ω - point X u T j ω|
  have hi (j : ℤ) (_ : j ∈ Finset.Ico a b) : Integrable (V j) X.law :=
    ((point_int X u T _).sub (point_int X u T _)).abs
  have hsum := integrable_finsetSum _ hi
  have hle (ω : Ω) : peak X u T 0 (Finset.Icc a b) hab ω ≤
      point X u T a ω + ∑ j ∈ Finset.Ico a b, V j ω := by
    exact Finset.sup'_le hab _ fun _ hy => chain (fun i => point X u T i ω) hy
  refine (integral_mono (peak_int X u T _ hab)
    ((point_int X u T a).add hsum) hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (point_int X u T a) hsum, point_eq X u T a, integral_finsetSum _ hi]
  refine add_le_add le_rfl ((Finset.sum_le_sum (fun j _ => point_step ht hd j)).trans_eq ?_)
  rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, ← Int.cast_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.nonempty_Icc.mp hab)), Int.cast_sub]

lemma radius (X : Diagram Ω) (u : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4 * ρ ≤ 1 ∧ 4 * ρ * allowance X u ≤ X.d/8 := by
  have hg := allowance_pos X u
  have hp : 0 < X.d/8 := by linarith only [X.d_pos]
  let a := min 1 (X.d/8 / allowance X u)
  have ha := lt_min zero_lt_one (div_pos hp hg)
  refine ⟨a/4,by unfold a; linarith only [ha],?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact ⟨min_le_left _ _, (le_div_iff₀ hg).mp (min_le_right _ _)⟩

lemma window_mean (ht : 0 ≤ T) (hd : 0 < D X u T)
    (hneg : (∫ ω, point X u T 0 ω ∂X.law) ≤ -(X.d/4))
    {ρ : ℝ} (hr : 4 * ρ * allowance X u ≤ X.d/8) (hR : 1 ≤ ρ * D X u T) (w : ℝ) :
    (∫ ω, peak X u T 0 (window w (ρ * D X u T)) (window_ne w hR) ω ∂X.law) ≤ -(X.d/8) := by
  refine (peak_mean ht hd (window_ne w hR)).trans ?_
  have he := mul_le_mul_of_nonneg_right (window_size w hR)
    (div_pos (allowance_pos X u) hd).le
  have eq : 4 * (ρ * D X u T) * (allowance X u / D X u T) = 4 * ρ * allowance X u := by
    rw [← mul_assoc, mul_assoc, mul_div_cancel₀ _ hd.ne']
  linarith only [hneg, he.trans_eq eq, hr]

end TetrominoDeposition.Speed.RaysCost
