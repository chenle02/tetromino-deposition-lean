/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Uniform bond error on the original slope
scale. Book, Chapter 20. Adapted from Sh/Scales/PairError.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairAverage

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}
open Speed Ages

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma uniform_error (I : Inputs.{u}) (V : Model.{u} g L ν) (E : Regular g L A f cap)
    (ha : Auxiliary.{u} g A cap) (hb : BoundedMultiplier.{u} g A cap)
    (ht : Terminal.{u} (g 0) A f) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N → ∀ T : Time, 1 ≤ T →
      err P N ν T ≤ K*f T := by
  obtain ⟨R,hR,hs⟩ := square_zero I V
  obtain ⟨C,c,_,hC,hc,ht⟩ := ht
  obtain ⟨D,k,M,U,_,hk,hM,hU,hp⟩ := pieces V E ha hb
  obtain ⟨G,d,hG,hd,hg⟩ := common_tail.{u} hk hM D hc hC
  let H := 2 * |tailFactor c C 1| + 8 * |tailFactor d (4+2*C) 1| * G
  let r := R + (4+2*C)*lastCost d
  have hr : 0 < r := by unfold r lastCost; positivity
  have hcap := E.1.1
  refine ⟨max ((1+R)*U^4/cap) ((H+k/4*r/cap+(1+R))/(k/4)),
    lt_max_of_lt_left (by positivity),?_⟩
  intro Ω _ P _ N hN T hT
  have ht' : (0:ℝ) < T := by exact_mod_cast zero_lt_one.trans_le hT
  have hB := (E.2.1 T hT).1
  have hB' := zero_lt_one.trans_le hB
  have hh := (E.2.1 T hT).2.1
  have hl := slope_floor V E hT
  have hsq := hs Ω P N hN T
  have h₀ := crude I V hN hsq
  rw [max_mul_of_nonneg _ _ hh.le]
  by_cases hq : U < order T
  · apply le_max_of_le_right
    have ht₁ := (ht T hT).2.1
    have h₁ := hg Ω P N I.1 hN T (g 0) (A T) (f T) hB' hh ht₁ (hp T hT hq)
    have h₂ := integrated I V hN hT ht₁ hB' hc (by positivity) hd hG hsq h₁
    exact rounded (show 0 < k/4 by positivity) hB hh hcap ht' hl
      (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _).le hr.le (by positivity) h₀ h₂
  apply le_max_of_le_left
  have hu : order T ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg T.coe_nonneg _) (le_of_not_gt hq) 4
  rw [order_four] at hu
  have hx := hl.trans (mul_le_mul_of_nonneg_left hu hh.le)
  apply h₀.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hcap]
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 1+R by positivity)]

end TetrominoDeposition.Sh.UprightScales.Compare
