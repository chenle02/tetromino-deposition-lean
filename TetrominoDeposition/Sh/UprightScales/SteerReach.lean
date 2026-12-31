/-
Le Chen. I4a, following SQ1 Q4c. A clock-space independent duration by induction on age.
Adapted for the anchor field from this project's Ages modules, SteerStep and SteerReach.
Adapted from Sh/Scales/SteerReach.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.SteerHalf
public import TetrominoDeposition.Sh.UprightScales.SteerLevel
public import TetrominoDeposition.Sh.UprightScales.SteerEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

open Ages.Diagram (SteerPlan steerCount steerSeries steerRisk steerRisk_step
  steer_grid_next steer_charge tailMomentConstant)
open Control (width width_pos steer_half HasChoices)

variable {g : ℝ → ℝ} {L B h : Time → ℝ} {ν : Measure (Profile ℝ)}
  {k K C cap D w θ : ℝ} {r T : Time} {i : ℕ} {P : SteerPlan 1 (g 0) 192 k K cap}

lemma reach_step {w' D' : ℝ} (hi : LineInput.{v}) (hm : Model.{v} g L ν)
    (hc : 0 < k) (hK : C ≤ K) (hV : 2*tailMomentConstant k C ≤ K)
    (hθ : 0 < θ) (hw : 0 < w) (hD : 0 < D)
    (hr' : (r:ℝ)/2 ≤ (2:ℝ)^(-θ)*r) (hw' : w/2 ≤ w') (hD' : D' ≤ (2:ℝ)^(-θ)*D)
    (hg : Choice.{v} (g 0) r D w C k 1 ∧ Choice.{v} (g 0) r D w C k (-1))
    (hp : Reach.{v} P θ (i+1) ((r:ℝ)/2) D' w') :
    Reach.{v} P θ i r D w := by
  obtain ⟨t,ht,A,hA,hm'⟩ := hp
  let R := k*steerCount P.J (i+1)*w'/2
  have hR : 0 < R := by
    have hh := mul_pos (zero_lt_two.trans_le (P.count (i+1))) ((half_pos hw).trans_le hw')
    unfold R
    linarith only [hh]
  have hz : 1 ≤ P.L*((i:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le P.hL (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hL := zero_lt_one.trans_le P.hL
  refine ⟨t+steerCount P.J i*(r:ℝ),⟨add_nonneg ht.1 (by positivity),?_⟩,
    A+steerCount P.J i*(P.L*(i+1)*D),⟨add_nonneg hA.1 (by positivity),?_⟩,?_⟩
  · refine steer_charge hθ P.hC ?_ ht.2 ?_
    · rw [mul_add]
      exact add_le_add hr' hD'
    exact mul_le_mul (P.costs i).1 (le_add_of_nonneg_right hD.le) r.val_nonneg
      ((Nat.cast_nonneg _).trans (P.costs i).1)
  · refine steer_charge hθ P.hC hD' hA.2 ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (P.costs i).2.1 hD.le
  intro S ms X x hx
  have ht' := aim_of_box (X := X) (u := 0) (a := t) (B := A) (m := 0)
    hR (show 0 ≤ steerRisk (i+1) by unfold steerRisk; positivity)
    (fun j hj => hm' X j (by rwa [sub_zero] at hj))
  refine (steer_level hi hm ht.1 hc hw hz hK hV hg ht' (steerCount P.J i) x hx).trans ?_
  exact (add_le_add le_rfl (P.err i w R hw (steer_grid_next hc hw hw' P.J i))).trans_eq
    (steerRisk_step i)

lemma steer_reach (P : SteerPlan 1 (g 0) 192 k K cap)
    (hi : LineInput.{v}) (hm : Model.{v} g L ν) (he : Regular g L B h cap)
    (hcap : cap ≤ 1/4) (hc : 0 < k) (hK : C ≤ K) (hV : 2*tailMomentConstant k C ≤ K)
    (hf : HasChoices.{v} g B cap C k) (hT : 1 ≤ T)
    {A : ℝ} (hA : 1 ≤ A) (had : Admissible.{v} g B cap T A)
    (hr : r ∈ Icc 1 T) (i : ℕ) :
    Reach.{v} P (1/8) i r (budget B T A r) (width g B cap T A r) := by
  obtain ⟨n,hb⟩ := exists_nat_ge (r:ℝ)
  induction n generalizing i r with
  | zero =>
    have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr.1
    rw [Nat.cast_zero] at hb
    linarith only [hb,h₁]
  | succ n ih =>
    rw [Nat.cast_succ] at hb
    have hd := budget_one he.2.1 hA hr
    have hv : localSlope g cap r (budget B T A r) ≤ cap :=
      (greatest hm.lip he.1.1 r (zero_lt_one.trans_le hd)).1.1.2
    rcases lt_or_eq_of_le hv with hl|hl
    · obtain ⟨hp,hw',hD',hr'⟩ := steer_half hm he hcap hA hr hl
      have hpr : r/2 ≤ r := half_le_self (show (0:Time) ≤ r from bot_le)
      have ht := (hf T hT A hA had r hr).2 hl
      have h₁ : (1:ℝ) ≤ (r:ℝ)/2 := by exact_mod_cast hp
      have hn : ((r/2:Time):ℝ) ≤ n := by
        rw [NNReal.coe_div,NNReal.coe_ofNat]
        linarith only [h₁,hb]
      have hstep := ih ⟨hp,hpr.trans hr.2⟩ (i+1) hn
      rw [NNReal.coe_div,NNReal.coe_ofNat] at hstep
      exact reach_step hi hm hc hK hV (by norm_num) (width_pos hm he hA hr)
        (zero_lt_one.trans_le hd) hr' hw' hD'.le ht hstep
    rw [width,hl]
    exact reach_end P hi hm hc he.1.1 (by norm_num) r.val_nonneg hd i

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
