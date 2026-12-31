/-
Le Chen. Choose a fixed safety margin, then make the extra interval fit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysPaths.Grid
public import TetrominoDeposition.Speed.AffineTails.DSize
public import TetrominoDeposition.Speed.AffineTails.BoxSpecialize
public import TetrominoDeposition.Speed.NearbyProof

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Ages AffineTails

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

lemma margin {c : ℝ} (hc : 0 < c) (C h n : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ 8*n ≤ A ∧ C * Real.exp (-(c*A)) ≤ 1/8 ∧
      (2 * (2*C) / (1 - Real.exp (-(c*h/16)))) * Real.exp (-(c*A)) ≤ 1/8 := by
  have ht : Tendsto (fun a : ℝ => Real.exp (-(c*a))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  have hl (k : ℝ) : ∀ᶠ a : ℝ in atTop, k * Real.exp (-(c*a)) ≤ 1/8 :=
    (ht.const_mul k).eventually (ge_mem_nhds (by norm_num))
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (8*n)).and
    ((hl C).and (hl _)))).exists

lemma scale_room (u M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ t : ℝ in atTop, M * horizonScale (affineMean X.law X.N X.B u) t ≤ t := by
  let D := horizonScale (affineMean X.law X.N X.B u)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
    (eventually_ge_atTop (M * D 1))
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with t hk h1
  have hp : 0 < t := by linarith
  have hd := horizonScale_mul_le X.pos X.clocks u (T := 1) le_rfl h1
  rw [mul_one] at hd
  refine (mul_le_mul_of_nonneg_left hd hM).trans ?_
  change M * (t ^ ((3:ℝ)/4) * D 1) ≤ t
  calc M * (t ^ ((3:ℝ)/4) * D 1)
      _ = M * D 1 * t ^ ((3:ℝ)/4) := by ring
      _ ≤ t ^ ((1:ℝ)/4) * t ^ ((3:ℝ)/4) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = t := by rw [← Real.rpow_add hp]; norm_num

lemma double_scale (u : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    horizonScale (affineMean X.law X.N X.B u) (2*t) ≤
      2 * horizonScale (affineMean X.law X.N X.B u) t := by
  refine (horizonScale_mul_le X.pos X.clocks u ht (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (horizonScale_ge_one X.pos X.clocks u ht))
  exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)

end TetrominoDeposition.Speed.RaysPaths
