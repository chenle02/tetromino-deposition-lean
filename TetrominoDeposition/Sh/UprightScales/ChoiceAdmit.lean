/-
Le Chen. I4a, following SQ1 Q4c. Admissibility on every smaller age, Chapter 20. Adapted
for the anchor field from this project's Ages modules, AdmitMoments and DeficitEstimate.
Adapted from Sh/Scales/ChoiceAdmit.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ChoiceMoments
public import TetrominoDeposition.Sh.UprightScales.Budget
public import TetrominoDeposition.Cell.Translations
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

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) {g : ℝ → ℝ}
  {L B h : Time → ℝ} {ν : Measure (Profile ℝ)} {r T : Time} {cap K : ℝ}

lemma speed_eq (hm : Model.{v} g L ν) : X.speed = g := (hm.laws Ω X.law X.N X.clocks).1

lemma kernel (hi : Inputs.{v}) : X.KernelInput := ⟨hi.1.1.2 Ω X.law X.N X.clocks⟩

lemma at_age (hi : Inputs.{v}) (hm : Model.{v} g L ν)
    (reg : Regular g L B h cap) (hK : 1 ≤ K) (had : Admissible.{v} g B cap T K)
    (hr : r ∈ Icc 1 T) :
    let D := budget B T K r
    let w := D / localSlope g cap r D
    Integrable (X.shortfall 0 r) X.law ∧
    (∫ ω, X.shortfall 0 r ω ∂X.law) ≤ D ∧
    Integrable (fun ω => (X.rise 0 r w ω)^2) X.law ∧
    (∫ ω, (X.rise 0 r w ω)^2 ∂X.law) ≤ D^2 := by
  intro D w
  have hD : 0 < D := zero_lt_one.trans_le (budget_one reg.2.1 hK hr)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast zero_lt_one.trans_le hr.1
  have hl : 0 < localSlope g cap r D :=
    (lt_min reg.1.1 (div_pos hD hr')).trans_le (cutoff_lower hm.lip reg.1.1 hr' hD)
  have hs : X.shortfall 0 r = fun ω => max ((r:ℝ)*g 0 - Upright.field X.N r 0 0 ω) 0 := by
    funext ω
    simp only [shortfall,X.speed_eq hm,X.score_zero,physical,Real.toNNReal_coe]
  have he : X.rise 0 r w = fun ω => UprightScales.rise (X.N ω) r w (g 0) := by
    funext ω
    simp only [rise,X.speed_eq hm,X.score_zero,physical,Real.toNNReal_coe,UprightScales.rise,Upright.field]
  have hb : (∫ ω, X.shortfall 0 r ω ∂X.law) +
      Real.sqrt (∫ ω, (X.rise 0 r w ω)^2 ∂X.law) ≤ D := by
    rw [hs,he]
    exact had r hr Ω X.law X.N X.clocks
  have h₀ : 0 ≤ (∫ ω, X.shortfall 0 r ω ∂X.law) := integral_nonneg fun _ => le_max_right _ _
  have iy : MemLp (X.score 0 r 0 0) 2 X.law := by
    obtain ⟨_,_,m⟩ := hi.1.2.2.2.1.1 2 (span (X.slab 0 r))
    unfold score
    simpa using ((m (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks (X.slab 0 r) le_rfl).1 0 .output 0).1
  exact ⟨((integrable_const _).sub (X.score_integrable hi 0 r 0 0)).pos_part,
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hb,
    rise_sq_integrable hi (div_pos hD hl).le iy.integrable_sq,
    (Real.sqrt_le_iff.mp ((le_add_of_nonneg_left h₀).trans hb)).2⟩

lemma admissible_moments (hi : Inputs.{v}) (hm : Model.{v} g L ν)
    (reg : Regular g L B h cap) (hK : 1 ≤ K) (had : Admissible.{v} g B cap T K)
    (hr : r ∈ Icc 1 T) :
    let D := budget B T K r
    X.LocalMoments (2*g 0) 0 r D (D / localSlope g cap r D) := by
  intro D
  refine ⟨?_,X.at_age hi hm reg hK had hr⟩
  intro p hp
  obtain ⟨hI,hM⟩ := score_mean_bound (X := X) hi hp.1 0
  have hu : Integrable (X.shortfall 0 p) X.law := ((integrable_const _).sub hI).pos_part
  refine (centred_moment hI hM hu).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hD : 1 ≤ D := budget_one reg.2.1 hK hr
  have hv := zero_lt_one.trans_le hm.speed
  rcases le_total 1 p with h₁|h₁
  · have h₂ : p.toNNReal ≤ r := by simpa using Real.toNNReal_mono hp.2
    have h₃ : 1 ≤ p.toNNReal := by simpa using Real.toNNReal_mono h₁
    have he := (X.at_age hi hm reg hK had ⟨h₃,h₂.trans hr.2⟩).2.1
    rw [Real.coe_toNNReal _ hp.1] at he
    have hrat := budget_ratio reg.2.1 hK h₃ h₂ hr.2
    have hrat' : 1 ≤ (r:ℝ)/p.toNNReal :=
      (one_le_div (by exact_mod_cast zero_lt_one.trans_le h₃ : 0 < (p.toNNReal:ℝ))).mpr
        (by exact_mod_cast h₂)
    have hleft := Real.one_le_rpow hrat' (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← hrat] at hleft
    exact he.trans (((one_le_div (zero_lt_one.trans_le
      (budget_one reg.2.1 hK ⟨h₃,h₂.trans hr.2⟩))).mp hleft).trans
      (le_mul_of_one_le_left (zero_le_one.trans hD) hm.speed))
  have hle : (∫ ω, X.shortfall 0 p ω ∂X.law) ≤ ∫ _ : Ω, g 0 ∂X.law := by
    refine integral_mono_ae hu (integrable_const _) ?_
    filter_upwards [(X.kernel hi).1] with ω hω
    have hn : 0 ≤ X.score 0 p 0 0 ω :=
      ((scoreMaxima (3/4) (by constructor <;> norm_num) _ hω.1 full 0 (X.slab 0 p) 0).2 hω.2 .output).2.1
    unfold shortfall
    rw [X.speed_eq hm]
    exact max_le ((sub_le_self _ hn).trans (mul_le_of_le_one_left hv.le h₁)) hv.le
  rw [integral_const,probReal_univ,one_smul] at hle
  exact hle.trans (le_mul_of_one_le_right hv.le hD)

lemma curvature_flat (hm : Model.{v} g L ν) (l : ℝ) :
    X.curvature 0 l = g l - g 0 := by
  rw [curvature,X.speed_eq hm,zero_add,zero_sub,hm.even]
  ring

lemma tests_out {η l H : ℝ} (hm : Model.{v} g L ν) (hp : 0 < H)
    (hs : ∀ {S : Type v} [MeasurableSpace S] (Y : Diagram S), Y.TestAt η 0 r l H) :
    Tests.{v} (g 0) η r H l := by
  intro S ms Q hq M hM
  let Y : Diagram S := ⟨Q,hq,M,hM⟩
  obtain ⟨h₁,_,h₂,h₃⟩ := hs Y
  have he : Y.rise 0 r (H/l) = fun ω => UprightScales.rise (M ω) r (H/l) (g 0) := by
    funext ω
    simp only [rise,Y.speed_eq hm,Y.score_zero,physical,Real.toNNReal_coe,UprightScales.rise,Upright.field]
    rfl
  rw [he] at h₂
  refine ⟨?_,Real.sqrt_le_iff.mpr ⟨hp.le,h₂⟩,?_⟩
  · intro p hpr
    have hb := h₁ p ⟨by positivity,by exact_mod_cast hpr⟩
    rw [Y.speed_eq hm,Y.score_zero,physical,Real.toNNReal_coe] at hb
    exact hb
  rw [zero_add,zero_sub,Y.score_zero,Y.score_zero,Y.speed_eq hm,physical,Real.toNNReal_coe] at h₃
  refine (measureReal_mono ?_).trans h₃
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  change H < Upright.field M r l 0 ω + Upright.field M r (-l) 0 ω - 2*r*g 0
  linarith only [hω]

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
