/-
Le Chen. I4a, following SQ1 Q4c. A uniform time at the saturated slope, Chapter 20.
Adapted for the anchor field from this project's Ages modules, SteerPlan and SteerEnd. Adapted
from Sh/Scales/SteerEnd.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.SteerPass
public import TetrominoDeposition.Ages.SteerStep
public import TetrominoDeposition.Ring.Join.LastStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

open Ages.Diagram (SteerPlan steerCount steerSeries steerRisk steeringNoiseCost
  steeringNoiseCost_ge steeringNoiseCost_pos steerSeries_ge)

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {g : ℝ → ℝ} {L : Time → ℝ} {ν : Measure (Profile ℝ)}
  {k K cap r D θ : ℝ}

def Reach (P : SteerPlan 1 (g 0) 192 k K cap) (θ : ℝ) (i : ℕ) (r D w : ℝ) : Prop :=
  ∃ t ∈ Icc 0 (P.C*steerSeries θ i*(r+D)), ∃ B ∈ Icc 0 (P.C*steerSeries θ i*D),
    ∀ {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω),
      ∀ x : ℤ, |(x:ℝ)| ≤ k*steerCount P.J i*w/2 →
        X.law.real (X.failure 0 t 0 B x 0) ≤ steerRisk i

lemma poisson_short {t : Time} {Y : Ω → ℕ} (ht : 192 ≤ (t:ℝ))
    (hy : HasLaw Y (poissonMeasure t) X.law) :
    X.law.real {ω | (Y ω:ℝ) < (t:ℝ)/2} ≤ 1/24 := by
  let j := ⌊(t:ℝ)/2⌋₊
  have hj : (j:ℝ) ≤ (t:ℝ)/2 := Nat.floor_le (by positivity)
  have he : Real.exp (-((t:ℝ)/8)) ≤ 1/24 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [Real.add_one_le_exp ((t:ℝ)/8),ht])
  refine le_trans ?_ ((Ring.Join.poisson_lower t j hj).trans he)
  unfold Measure.real
  rw [← hy.map_eq,Measure.map_apply_of_aemeasurable hy.aemeasurable
    (show MeasurableSet {n | n ≤ j} from measurableSet_Iic)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω =>
    Nat.le_floor (le_of_lt hω))

lemma at_cap (h : LineInput.{v}) (hm : Model.{v} g L ν) (X : Diagram Ω)
    {t : Time} {B : ℝ} (ht : 192 ≤ (t:ℝ)) (hb : (t:ℝ)*g 0 ≤ B)
    (x : ℤ) (hx : |(x:ℝ)| ≤ (t:ℝ)/2) :
    X.law.real (X.failure 0 t 0 B x 0) ≤ 1/12 := by
  let q := initialWindow t
  obtain ⟨hs,hl⟩ := h.1.2.2.1 (3/4) (by constructor <;> norm_num)
  obtain ⟨hr,hl'⟩ := hl Ω X.law X.N X.clocks .output q 0
  rw [show span q = t by simp [q,span,initialWindow]] at hr hl'
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (poisson_short ht hr) (poisson_short ht hl')).trans (by norm_num)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(X.kernel h).1] with ω hω hbad
  by_contra hsmall
  have hp : (t:ℝ)/2 ≤ (reachRight (3/4) .output (X.N ω) q 0:ℝ) := le_of_not_gt (not_or.mp hsmall).1
  have hn : (t:ℝ)/2 ≤ (reachLeft (3/4) .output (X.N ω) q 0:ℝ) := le_of_not_gt (not_or.mp hsmall).2
  have hmem : x ∈ anchorReach (3/4) .output (X.N ω) q 0 := by
    rw [hs _ hω.1 hω.2]
    constructor
    · have he : -((reachLeft (3/4) .output (X.N ω) q 0 : ℕ):ℝ) ≤ x := by
        linarith only [(neg_le_abs (x:ℝ)).trans (hx.trans hn)]
      exact_mod_cast he
    · exact_mod_cast (le_abs_self (x:ℝ)).trans (hx.trans hp)
  simp only [q,anchorReach,mem_ofPred_eq,EndFixed.start,EndFixed.finish,zero_add,
    initialWindow] at hmem
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hmem
  obtain ⟨cs,_,he⟩ := Control.best_word hω.1 ha.symm
  rw [fail_iff,X.speed_eq hm,← ha,WithBot.coe_lt_coe] at hbad
  have hbnd := reward_bounds (ρ := 3/4) (by constructor <;> norm_num) cs
  linarith only [hbad,he,hb,hbnd.1,Nat.cast_nonneg (α := ℝ) cs.length]

lemma reach_end (P : SteerPlan 1 (g 0) 192 k K cap) (hi : LineInput.{v})
    (hm : Model.{v} g L ν) (hc : 0 < k) (hcap : 0 < cap) (hθ : 0 < θ)
    (hr : 0 ≤ r) (hD : 1 ≤ D) (i : ℕ) : Reach.{v} P θ i r D (D/cap) := by
  let B := 1+k*steerCount P.J i/(2*cap)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hb := zero_lt_one.trans_le hB
  have hd := zero_lt_one.trans_le hD
  have hv := zero_lt_one.trans_le hm.speed
  have ht := steeringNoiseCost_ge (a := 1) (J := 192) zero_le_one hv (by norm_num) hB
  let A := steeringNoiseCost 1 (g 0) 192 B
  have hp : 0 < A := lt_of_lt_of_le (by positivity) ht
  have hs : A ≤ P.C*steerSeries θ i :=
    (P.costs i).2.2.trans (mul_le_mul_of_nonneg_left (steerSeries_ge hθ i) P.hC.le)
  refine ⟨192*B*D,⟨by positivity,?_⟩,A*D,⟨(mul_pos hp hd).le,
    mul_le_mul_of_nonneg_right hs hd.le⟩,?_⟩
  · exact mul_le_mul (ht.trans hs) (le_add_of_nonneg_left hr) hd.le (hp.le.trans hs)
  intro S ms X x hx
  have hx' : |(x:ℝ)| ≤ B*D := by
    unfold B
    rw [add_mul,one_mul]
    refine hx.trans (le_add_of_nonneg_of_le hd.le (le_of_eq ?_))
    field_simp
  let t : Time := ⟨192*B*D,by positivity⟩
  have ht' : 192 ≤ (t:ℝ) := by
    change 192 ≤ 192*B*D
    linarith only [one_le_mul_of_one_le_of_one_le hB hD]
  have hc' : (t:ℝ)*g 0 ≤ A*D := by
    change 192*B*D*g 0 ≤ steeringNoiseCost 1 (g 0) 192 B * D
    unfold steeringNoiseCost
    linarith only [mul_pos hb hd,hd]
  refine (at_cap hi hm X ht' hc' x ?_).trans ?_
  · change _ ≤ 192*B*D/2
    linarith only [hx',mul_pos hb hd]
  · exact le_trans (by norm_num : (1:ℝ)/12 ≤ 5/48) (le_add_of_nonneg_right (by positivity))

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
