/-
Le Chen. I4a, following SQ1 Q4. Choices at each admissible age and steering, Chapter 20.
Adapted from Sh/Scales/ChoicesAndSteering.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.SteerReach
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical Cell

universe u

open Ages.Diagram (SteerPlan steer_plan steerCount steerSeries steerRisk steerSeries_pos
  tailMomentConstant)
open TetrominoDeposition.Sh.UprightScales.Path (Diagram)

namespace Control

variable {g : ℝ → ℝ} {L B h : Time → ℝ} {ν : Measure (Profile ℝ)}
  {k C K M v D w cap : ℝ} {r : Time}

lemma choice_weaken {sign : ℝ} (hp : Choice.{u} v r D w C k sign) (hC : C ≤ M) :
    Choice.{u} v r D w M k sign := by
  obtain ⟨f,hf,ht⟩ := hp
  refine ⟨f,hf,?_⟩
  intro S ms Q hq N hn
  obtain ⟨ha,hb,hc,hd⟩ := ht S Q N hn
  exact ⟨ha,hb,hc,fun z hz => (hd z hz).trans
    (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)⟩

lemma connect_of_reach (P : SteerPlan 1 (g 0) 192 k K cap) (hm : Model.{u} g L ν)
    (hd : 0 < D) (hw : 0 < w) (hM : P.C*steerSeries (1/8) 0 ≤ M)
    (hr : Path.Diagram.Reach.{u} P (1/8) 0 r D w) :
    ∃ τ : Time, (τ:ℝ) ≤ M*((r:ℝ)+D) ∧ Connect.{u} (g 0) τ D w M := by
  obtain ⟨t,ht,A,hA,h⟩ := hr
  let τ : Time := ⟨t,ht.1⟩
  refine ⟨τ,ht.2.trans (mul_le_mul_of_nonneg_right hM (add_nonneg r.val_nonneg hd.le)),?_⟩
  intro S ms Q hq N hn x hx
  let X : Diagram S := ⟨Q,hq,N,hn⟩
  have hx' : |(x:ℝ)| ≤ k*steerCount P.J 0*w/2 := by
    linarith only [hx,hw,mul_le_mul_of_nonneg_right (P.count 0) hw.le]
  refine le_trans ?_ ((h X x hx').trans (by norm_num [steerRisk]))
  change X.law.real _ ≤ _
  refine measureReal_mono ?_
  intro ω hω
  change ω ∈ X.failure 0 τ 0 A x 0
  rw [Path.Diagram.fail_iff,X.speed_eq hm]
  exact lt_of_lt_of_le hω (WithBot.coe_le_coe.mpr (sub_le_sub_left
    (hA.2.trans (mul_le_mul_of_nonneg_right hM hd.le)) _))

lemma auxiliary (hi : Inputs.{u}) (hm : Model.{u} g L ν) (he : Regular g L B h cap)
    (hcap : cap ≤ 1/4) (hC : 0 < C) (hc : 0 < k) (hf : HasChoices.{u} g B cap C k) :
    Auxiliary.{u} g B cap := by
  let K := max C (2*tailMomentConstant k C)
  have hK : C ≤ K := le_max_left _ _
  obtain ⟨P⟩ := steer_plan (a := 1) (H := 192) one_pos (zero_lt_one.trans_le hm.speed)
    (by norm_num) hc (hC.trans_le hK) he.1.1
  let M := max C (P.C*steerSeries (1/8) 0)
  have hM : C ≤ M := le_max_left _ _
  refine ⟨M,k,hC.trans_le hM,hc,?_⟩
  intro T hT A hA had r hr D l w
  obtain ⟨ht,hp⟩ := hf T hT A hA had r hr
  refine ⟨tails_weaken ht hC le_rfl hM,fun hl =>
    ⟨choice_weaken (hp hl).1 hM,choice_weaken (hp hl).2 hM⟩,?_⟩
  exact connect_of_reach P hm (zero_lt_one.trans_le (budget_one he.2.1 hA hr))
    (width_pos hm he hA hr) (le_max_right _ _)
    (Path.Diagram.steer_reach P hi hm he hcap hc hK (le_max_right _ _) hf hT hA had hr 0)

end Control

/-- Q4c. The duration is uniform over the initial site and the law of the clocks. -/
theorem choicesAndSteering : ChoicesAndSteering.{u} := by
  intro hi hp g L ν hm
  obtain ⟨δ,hδ,hδ',hc⟩ := Control.all_choices hi hp hm
  refine ⟨δ,hδ,hδ'.trans (by norm_num),?_⟩
  intro cap hcap B h he
  obtain ⟨_,_,hC,hk,hf⟩ := hc cap hcap B h he
  exact Control.auxiliary hi hm he (hcap.2.trans hδ') hC hk hf

end TetrominoDeposition.Sh.UprightScales
