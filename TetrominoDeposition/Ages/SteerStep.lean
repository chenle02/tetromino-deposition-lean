/-
Le Chen. Passing from the half duration to the whole duration. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerEnd
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a M H k K cap u θ r D w γ : ℝ} {i : ℕ} {P : SteerPlan a M H k K cap}

lemma steer_charge {t b c p q : ℝ} (hθ : 0 < θ) (hc : 0 < c)
    (hq : q ≤ (2:ℝ)^(-θ)*p) (ht : t ≤ c*steerSeries θ (i+1)*q)
    (hb : b ≤ c*((i:ℝ)+1)^3*p) : t+b ≤ c*steerSeries θ i*p := by
  rw [steerSeries_step hθ i]
  have he := ht.trans (mul_le_mul_of_nonneg_left hq
    (mul_pos hc (steerSeries_pos hθ _)).le)
  linarith only [he,hb]

lemma reach_step {w' D' : ℝ} (h : LineInput.{v}) (hk : X.KernelInput)
    (hc : 0 < k) (hθ : 0 < θ) (hr : 0 ≤ r) (hw : 0 < w) (hD : 0 < D)
    (hr' : r/2 ≤ (2:ℝ)^(-θ)*r) (hw' : w/2 ≤ w') (hD' : D' ≤ (2:ℝ)^(-θ)*D)
    (hg : X.TwoStarts k K u r D w) (hp : X.Reach P u θ (i+1) (r/2) D' w') :
    X.Reach P u θ i r D w := by
  obtain ⟨t,ht,B,hB,m,hm⟩ := hp
  let R := k*steerCount P.J (i+1)*w'/2
  have hR : 0 < R := by
    have hh := mul_pos (zero_lt_two.trans_le (P.count (i+1))) ((half_pos hw).trans_le hw')
    unfold R
    linarith only [hh]
  have hz : 1 ≤ P.L*((i:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le P.hL (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have ht' := aim_of_box hR (show 0 ≤ steerRisk (i+1) by unfold steerRisk; positivity) hm
  obtain ⟨b,hb⟩ := steer_level h hk ht.1 hr hc hw hz hg ht' (steerCount P.J i)
  have hL := zero_lt_one.trans_le P.hL
  refine ⟨t+steerCount P.J i*r,⟨add_nonneg ht.1 (by positivity),?_⟩,
    B+steerCount P.J i*(P.L*(i+1)*D),⟨add_nonneg hB.1 (by positivity),?_⟩,
    b,fun x hx => (hb x hx).trans ?_⟩
  · refine steer_charge hθ P.hC ?_ ht.2 ?_
    · rw [mul_add]
      exact add_le_add hr' hD'
    exact mul_le_mul (P.costs i).1 (le_add_of_nonneg_right hD.le) hr
      ((Nat.cast_nonneg _).trans (P.costs i).1)
  · refine steer_charge hθ P.hC hD' hB.2 ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (P.costs i).2.1 hD.le
  exact (add_le_add le_rfl (P.err i w R hw (steer_grid_next hc hw hw' P.J i))).trans_eq
    (steerRisk_step i)

end Diagram

end TetrominoDeposition.Ages
