/-
Le Chen. I4a, following SQ1 Q4c. Auxiliary tails and the forced gain, Chapter 20. Adapted
from Ages/TailChange and LargeGain, and the Q4a field transfer. Adapted from
Sh/Scales/ChoiceGain.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ChoiceAdmit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical Cell

universe u

namespace Control

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

variable {v D J l c C η A W : ℝ} {r : Time}

lemma allowance (ht : Tails.{u} v r (J*D) l C c)
    (hc : 0 < c) (hC : 0 < C) (hJ : 1 ≤ J) (hD : 0 < D) (hl : 0 < l) :
    Tails.{u} v r D l (C+Real.exp c) (c/J) := by
  intro S ms Q hq M hn z _
  have hj := zero_lt_one.trans_le hJ
  rcases le_total 1 (z/J) with h | h
  · obtain ⟨ha,hb⟩ := ht S Q M hn _ h
    have hp : C * Real.exp (-(c*(z/J))) ≤ (C+Real.exp c) * Real.exp (-(c/J*z)) := by
      rw [show c*(z/J) = c/J*z by ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le)
        (Real.exp_pos _).le
    have heq : z/J * (J*D) = z*D := by rw [← mul_assoc,div_mul_cancel₀ _ hj.ne']
    constructor
    · intro F hw
      have h' := ha F fun i hi j hj => (hw i hi j hj).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_left hD.le hJ) hl.le)
      unfold Upright.Scale.Excess at h' ⊢
      rw [heq] at h'
      exact h'.trans hp
    intro p h₁
    have h' := hb p h₁
    rw [heq] at h'
    exact h'.trans hp
  have h₁ : 1 ≤ (C+Real.exp c) * Real.exp (-(c/J*z)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.one_le_exp_iff,show -(c/J*z) = -(c*(z/J)) by ring]
    linarith only [mul_le_mul_of_nonneg_left h hc.le]
  exact ⟨fun _ _ => measureReal_le_one.trans h₁,fun _ _ => measureReal_le_one.trans h₁⟩

lemma joint_law (q : AnchorLayer.{u}) (hn : Clocks P N)
    {S : Type u} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {M : S → Counts} (hm : Clocks Q M) :
    IdentDistrib (fun ω => anchorField (3/4) (N ω)) (fun ω => anchorField (3/4) (M ω)) P Q := by
  have hd : IdentDistrib N M P Q := independent_family hn.2.2.1 hm.2.2.1
    (fun _ => hn.1.eval) (fun _ => hm.1.eval) fun i => site_law hn hm i i
  obtain ⟨f,hf,he⟩ := q.1.1 (3/4) (by constructor <;> norm_num)
  let F : Counts → AnchorField := fun n i w => f (w,n) i
  have hF : Measurable F := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun w => ?_
    exact (measurable_pi_apply i).comp (hf.comp (measurable_const.prodMk measurable_id))
  have h := hd.comp hF
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_))
  · filter_upwards [q.1.2 Ω P N hn] with ω h
    exact funext fun i => funext fun w => he _ h.1 h.2 w i
  · filter_upwards [q.1.2 S Q M hm] with ω h
    exact funext fun i => funext fun w => he _ h.1 h.2 w i

open TetrominoDeposition.Sh.UprightScales.Path (Diagram)

lemma gain_law (hi : Inputs.{u}) {S : Type u} [MeasurableSpace S] (X : Diagram Ω)
    (Y : Diagram S) (r l : ℝ) :
    IdentDistrib (X.tiltGain 0 r l) (Y.tiltGain 0 r l) X.law Y.law := by
  let w := initialWindow r.toNNReal
  let f := fun (Z : AnchorField) (a : ℝ) => (Z 0 w).2 .output a
  have hf (a : ℝ) : Measurable fun Z => f Z a := Path.Diagram.output_meas 0 w a
  have h := (joint_law hi.1 X.clocks Y.clocks).comp
    (((hf (0+l)).add (hf (0-l))).sub ((measurable_const (a := (2:ℝ))).mul (hf 0)))
  unfold Path.Diagram.tiltGain
  simp only [X.score_zero,Y.score_zero]
  exact h

def TestRule (v : ℝ) (η A C c : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ r : Time, 1 ≤ r → ∀ H : ℝ, 1 ≤ H → ∀ l ∈ Ioc (0 : ℝ) 1,
    Tests.{u} v η r H l → Tails.{u} v r H l C c ∧ (r : ℝ) * (g (l/4)-v) ≤ A*H

variable {g : ℝ → ℝ} {L : Time → ℝ} {ν : Measure (Profile ℝ)}

def Local (v : ℝ) (r : Time) (D l : ℝ) : Prop :=
  ∀ {S : Type u} [MeasurableSpace S] (X : Diagram S), X.LocalMoments (2*v) 0 r D (D/l)

lemma local_tails (hi : Inputs.{u}) (hm : Model.{u} g L ν) (hp : TestRule.{u} (g 0) η A C c g)
    (hr : 1 ≤ r) (hD : 1 ≤ D) (hl : l ∈ Ioc 0 1) (hd : r*(g l-g 0) ≤ D)
    (hmom : Local.{u} (g 0) r D l) {n : ℕ} (hn : 3 ≤ n) (hv : 2*g 0 ≤ n)
    (he : 4 ≤ (n:ℝ)*η) (hc : 0 < c) (hC : 0 < C) :
    Tails.{u} (g 0) r D l (C+Real.exp c) (c/n) := by
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hH := one_le_mul_of_one_le_of_one_le h₁ hD
  refine allowance (hp r hr _ hH l hl (Path.Diagram.tests_out hm
    (zero_lt_one.trans_le hH) ?_)).1 hc hC h₁ (zero_lt_one.trans_le hD) hl.1
  intro S ms X
  exact (hmom X).test hi (X.kernel hi) (by positivity) hl (zero_lt_one.trans_le hD)
    (by rwa [X.curvature_flat hm]) hn hv he

lemma forced_gain (hi : Inputs.{u}) (hm : Model.{u} g L ν) (hp : TestRule.{u} (g 0) η A C c g)
    (hr : 1 ≤ r) (hD : 1 ≤ D) (hl : 0 < l) (hd : r*(g l-g 0) = D)
    (hmom : Local.{u} (g 0) r D l) (hJ : 1 ≤ J) (hv : 2*g 0 ≤ J)
    (he : 8*(2*g 0) ≤ J*η) (hW : 4 ≤ W) (hj : J ≤ W) (hA : 4*A*J < W)
    (hs : W*l ≤ 1) (X : Diagram Ω) :
    η/2 < X.law.real {ω | J*D/2 < X.tiltGain 0 r (W*l) ω} := by
  have hD' := zero_lt_one.trans_le hD
  have hJ' := zero_lt_one.trans_le hJ
  have hW' := hJ'.trans_le hj
  have hH := one_le_mul_of_one_le_of_one_le hJ hD
  have hw : J*D/(W*l) ≤ D/l := by
    rw [div_le_div_iff₀ (mul_pos hW' hl) hl]
    linarith only [mul_le_mul_of_nonneg_right hj (mul_pos hD' hl).le]
  by_contra! hg
  have ht : Tests.{u} (g 0) η r (J*D) (W*l) := by
    refine Path.Diagram.tests_out hm (zero_lt_one.trans_le hH) ?_
    intro S ms Y
    have hq := hmom Y
    obtain ⟨ih,hb⟩ := Path.Diagram.rise_sq_mono hi (by positivity : 0 ≤ J*D/(W*l)) hw hq.2.2.2.1
    have hy : Y.law.real {ω | J*D/2 < Y.tiltGain 0 r (W*l) ω} ≤ η/2 :=
      (congrArg ENNReal.toReal ((gain_law hi Y X r (W*l)).measure_mem_eq
        (s := Ioi (J*D/2)) measurableSet_Ioi)).le.trans hg
    exact ⟨fun p hpr => (hq.1 p hpr).trans (mul_le_mul_of_nonneg_right hv hD'.le),ih,
      hb.trans (hq.2.2.2.2.trans (pow_le_pow_left₀ hD'.le (le_mul_of_one_le_left hD'.le hJ) 2)),
      Y.gain_test hy (hq.centre_tail hi (by positivity) hD' hJ' he)⟩
  have hb := (hp r hr _ hH _ ⟨mul_pos hW' hl,hs⟩ ht).2
  have ha : 4/W ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hW').mpr hW⟩
  have hx := hm.convex.2 (mem_univ (W*l/4)) (mem_univ 0) ha.1 (sub_nonneg.mpr ha.2)
    (show 4/W + (1-4/W) = 1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,show 4/W*(W*l/4) = l by field_simp] at hx
  have hh := mul_le_mul_of_nonneg_left
    (show g l-g 0 ≤ 4/W*(g (W*l/4)-g 0) by linarith only [hx]) r.val_nonneg
  change (r:ℝ)*(g l-g 0) ≤ (r:ℝ)*(4/W*(g (W*l/4)-g 0)) at hh
  rw [hd,show (r:ℝ)*(4/W*(g (W*l/4)-g 0)) = 4*(r*(g (W*l/4)-g 0))/W by ring] at hh
  linarith only [(le_div_iff₀ hW').mp hh,mul_lt_mul_of_pos_right hA hD',hb]

end Control

end TetrominoDeposition.Sh.UprightScales
