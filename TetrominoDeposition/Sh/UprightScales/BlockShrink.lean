/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. A common small exponential scale and its two
consequences. Book, Chapter 20. Adapted from Sh/Scales/BlockShrink.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockCenter
public import TetrominoDeposition.Sh.UprightScales.BlockLoose

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Mult

open Graphical
open Cell hiding later

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B l C c z V D h : ℝ} {F : Finset ℤ}

variable {X : Stage.{u} C c} {W Q b w μ : ℝ}

lemma small_test (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) (hQ : 1 ≤ Q) (hW : 1 ≤ W) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ X : Stage.{u} C c, ∀ r, X.active r →
      X.D r ≤ W*r → U ≤ X.K →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      Small P N r (Upright.Growth.mean P N r 0) (X.D r) (Q*X.w r) b := by
  obtain ⟨R,Z,hR,_,hf⟩ := large_threshold.{u} hc hC hb hQ
  obtain ⟨U,hU,hu⟩ := center_bound.{u} hc hC hW
    (by positivity : 0 < b/4) (Real.exp_pos (-Z)) hQ
  refine ⟨max U (W*R),hU.trans (le_max_left _ _),?_⟩
  intro X r hr hD hk Ω _ P _ N H z hz F hF
  obtain ⟨hu',hr'⟩ := max_le_iff.mp hk
  rcases le_total Z z with h|h
  · exact hf X r hr (le_of_mul_le_mul_left ((hr'.trans (Stage.large hr)).trans hD)
      (zero_lt_one.trans_le hW)) Ω P N H z h F hF
  refine le_trans (measureReal_mono ?_) ((hu X r hr hD hu' Ω P N H F hF).trans
    (Real.exp_le_exp.mpr (neg_le_neg h)))
  rintro ω ⟨i,hi,hi'⟩
  exact ⟨i,hi,lt_of_le_of_lt (add_le_add
    (by linarith only [le_mul_of_one_le_left (mul_pos hb (Stage.pos hr)).le hz]) le_rfl) hi'⟩

lemma small_shortfall (hr : X.active r) (H : Clocks P N) (hk : 8 ≤ X.K)
    (hd : (r:ℝ)*X.v - Upright.Growth.mean P N r 0 ≤ X.D r/8) :
    (∫ ω, max ((r:ℝ)*X.v - Upright.field N r 0 0 ω) 0 ∂P) ≤ X.D r/4 := by
  let m := Upright.Growth.mean P N r 0
  have hi := (speed_data X.I X.V H).1 r 0
  have hj : Integrable (fun ω => |Upright.field N r 0 0 ω - m|) P := (hi.sub (integrable_const m)).abs
  have hl : 0 ≤ X.L r := by rw [← (X.V.laws _ P N H).2]; exact integral_nonneg fun _ => abs_nonneg _
  have hle : 8*X.L r ≤ X.D r :=
    (mul_le_mul_of_nonneg_right hk hl).trans (Stage.fluct hr)
  have ht : (∫ ω, max ((r:ℝ)*X.v - Upright.field N r 0 0 ω) 0 ∂P) ≤
      ∫ ω, X.D r/8 + |Upright.field N r 0 0 ω - m| ∂P := by
    refine integral_mono (((integrable_const _).sub hi).sup (integrable_const _))
      ((integrable_const _).add hj) ?_
    intro ω
    apply max_le
    · unfold m
      linarith only [hd,neg_le_abs (Upright.field N r 0 0 ω - Upright.Growth.mean P N r 0)]
    · have := Stage.pos hr
      positivity
  rw [integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul] at ht
  change _ ≤ X.D r / 8 + Upright.Growth.mad P N r 0 at ht
  rw [(X.V.laws _ P N H).2] at ht
  linarith only [ht,hle]

def Within (P : Measure Ω) (N : Ω → Counts) (r : Time) (v D w : ℝ) :=
  (∫ ω, max ((r:ℝ)*v - Upright.field N r 0 0 ω) 0 ∂P) +
    Real.sqrt (∫ ω, (rise (N ω) r w v)^2 ∂P) ≤ D

lemma loose (I : AnchorLayer.{u}) (H : Clocks P N) (hv : 0 ≤ v) (hr : 1 ≤ r)
    (hb : 0 < b) (hb' : tailFactor 1 1 2 * b^2 ≤ 1/64)
    {cap : ℝ} (hc : 0 < cap) (hd : looseSize b cap v * r ≤ D)
    (hw : 0 ≤ w) (hw' : w ≤ D/cap) : Within P N r v (D/2) w := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hq : looseSize b cap v ≤ D :=
    (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) hr').trans hd
  have hD : 0 < D := (zero_lt_one.trans_le (le_max_left _ _)).trans_le hq
  have hs := rise_norm (t := r) (v := v) I H hw hb hD hb' fun z hz =>
    (crude I H r w _ hw).trans (crude_scale hb hc hv hr' hz hd hw')
  have h₁ : 8*v*r ≤ D := (mul_le_mul_of_nonneg_right
    (show 8*v ≤ looseSize b cap v from (le_max_left _ _).trans (le_max_right _ _))
    (zero_le_one.trans hr')).trans hd
  have hi : (∫ ω, max ((r:ℝ)*v - Upright.field N r 0 0 ω) 0 ∂P) ≤ (r:ℝ)*v := by
    by_cases he : Integrable (fun ω => max ((r:ℝ)*v - Upright.field N r 0 0 ω) 0) P
    · refine (integral_mono_ae he (integrable_const ((r:ℝ)*v)) ?_).trans_eq (by simp)
      filter_upwards [(fields I H).1] with ω hn
      have h := flat_extend (x := 0) (y := 0) (d := 0) hn
        (show (0:Time) ≤ r from bot_le)
        (by rw [WithBot.coe_zero]; exact best_self (by constructor <;> norm_num) hn bot_le)
      rw [← flat_run hn,flat_zero hn,zero_add,← flat_run hn] at h
      exact max_le (sub_le_self _ h) (mul_nonneg (zero_le_one.trans hr') hv)
    · rw [integral_undef he]
      exact mul_nonneg (zero_le_one.trans hr') hv
  unfold Within
  linarith only [hs,h₁,hi,hD]

lemma shrink (hc : 0 < c) (hC : 0 < C) (v cap : ℝ) :
    ∃ b W U : ℝ, 0 < b ∧ tailFactor 1 1 2 * b^2 ≤ 1/64 ∧ W = looseSize b cap v ∧
      8 ≤ U ∧ ∀ X : Stage.{u} C c, X.v = v → X.cap = cap → U ≤ X.K →
      ∀ r, X.active r → ∀ w, 0 ≤ w → w ≤ X.w r →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → Within P N r v (X.D r/2) w := by
  obtain ⟨A,hA,hdec⟩ := chainCost_decay
  obtain ⟨Q,hQ,hfine⟩ := fine_block.{u} hc hC
  obtain ⟨b,hb,hb',hsq⟩ := small_factor _ (by positivity : 0 < min (1/2:ℝ) (1/16/A))
  let W := looseSize b cap v
  have hW : 1 ≤ W := le_max_left _ _
  obtain ⟨U,_,hu⟩ := small_test.{u} hc hC hb (hQ.trans (le_max_left Q 2)) hW
  refine ⟨b,W,max 8 U,hb,hsq,rfl,le_max_left _ _,?_⟩
  intro X hv hcap hk r hr w hw hw' Ω _ P _ N H
  subst v cap
  have hd := Stage.pos hr
  have hl := Stage.slope hr
  have hv' : 0 ≤ X.v := zero_le_one.trans X.V.speed
  rcases le_total (W*r) (X.D r) with h|h
  · refine loose X.I.1 H hv' hr.1 hb hsq X.E.1.1 h hw (hw'.trans ?_)
    have h' := (le_mul_of_one_le_left (Stage.real_pos hr).le hW).trans h
    exact le_trans (short_width X.V.lip X.E.1.1 (Stage.real_pos hr) hd)
      (max_le le_rfl (h'.trans (le_div_iff₀ X.E.1.1 |>.mpr
        (mul_le_of_le_one_right hd.le X.E.1.2))))
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  have hj := hu X r hr h hk₂ Ω P N H
  have ht := hfine X.I.1 H (Stage.tails hr) hd hl (by positivity : 0 < 2*b)
    (by linarith only [(le_min_iff.mp hb').1]) (zero_lt_one.trans_le hr.1)
    (Stage.deficit hr H) (by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      intro z hz F hF
      exact hj z hz F fun i hi j hj' => (hF i hi j hj').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Stage.width hr).le))
  have hQ' := zero_lt_one.trans_le hQ
  have he := from_block X.I X.V X.E H hr.1 ht (by positivity) (by positivity) hdec
  rw [mul_div_cancel₀ _ (Stage.real_pos hr).ne'] at he
  have ha := (le_div_iff₀' hA).mp (le_min_iff.mp hb').2
  change (r:ℝ)*X.v ≤ _ at he
  have h₁ := small_shortfall hr H hk₁ (by linarith only [he,mul_le_mul_of_nonneg_right ha hd.le])
  have h₂ := rise_norm (t := r) (v := X.v) X.I.1 H hw hb hd hsq (by
    intro z hz
    have hf : narrow (box w) (max Q 2 * X.w r) := fun i hi j hj' =>
      (box_width w i hi j hj').trans (mul_le_mul (le_max_right _ _) hw' hw
        (zero_le_two.trans (le_max_right _ _)))
    refine le_trans (measureReal_mono ?_) (hj z hz _ hf)
    rintro ω ⟨i,hi,he'⟩
    exact ⟨i,hi,lt_of_le_of_lt (add_le_add le_rfl ((speed_data X.I X.V H).2.1 r)) he'⟩)
  unfold Within
  linarith only [h₁,h₂,hd]

end TetrominoDeposition.Sh.UprightScales.Mult
