/-
Le Chen. I4b, following SQ1 Q5d(c). Short steering, from Sh/UprightScales/SteerPass.
Adapted from this project’s Ages modules, GapSteerTerminal, GapSteerScale, GapSteerSmall.
Adapted from Sh/Decay/NoRow/Steer.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma success_check {ω : Ω} (hn : good (X.N ω)) (a p u B : ℝ) (x y : ℤ) :
    ω ∈ X.success a p u B x y ↔
      let k := pairValue (3/4) (X.N ω) (X.slab a p) x y
      0 ≤ k ∧ p*X.speed u-B ≤ k+u*((x:ℝ)-y) := by
  unfold success HasScore slabWeight pairValue
  simp only [mem_ofPred_eq]
  cases h : best (3/4) (X.N ω) full (X.slab a p).val.1 (X.slab a p).val.2 x y with
  | bot => simp
  | coe k =>
    obtain ⟨cs,_,he⟩ := ((best_coe hn (X.slab a p).property).mp h).1
    have hk : 0 ≤ k := by rw [he,reward]; linarith only [Nat.cast_nonneg (α := ℝ) cs.length]
    simp [hk]

lemma success_law (h : LineInput.{v}) (hk : X.KernelInput) (p u B : ℝ) (x y : ℤ) :
    X.law.real (X.success 0 p u B x y) = X.law.real (X.success 0 p u B (x-y) 0) := by
  let q := X.slab 0 p
  let f := fun Z : AnchorField => (Z 0 q).1 (x-y)
  have hf : Measurable f := measurable_id.eval.eval.fst.eval
  let E := {Z : AnchorField | (0 ≤ f Z ∧ p*X.speed u-B ≤ f Z+u*((x:ℝ)-y))}
  have me : MeasurableSet E := ((measurableSet_le measurable_const hf).inter
    (measurableSet_le measurable_const (hf.add measurable_const)))
  have hd := (h.1.1 (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks).1 y
  apply congrArg ENNReal.toReal
  refine Eq.trans (measure_congr ?_) ((hd.measure_mem_eq me).trans (measure_congr ?_))
  · filter_upwards [hk.1] with ω hω
    simp only [success_check hω.1,mem_preimage,E,mem_ofPred_eq,f,
      shift,anchorField,q,zero_add,add_sub_cancel]
  · filter_upwards [hk.1] with ω hω
    simp only [success_check hω.1,mem_preimage,E,mem_ofPred_eq,f,
      anchorField,q,zero_add,Int.cast_sub,Int.cast_zero,sub_zero]

lemma shorter_steer (G : X.GapSetup ν cap) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℝ, 1 ≤ r → ∃ τ ∈ Icc 0 (A*r),
      ∀ x y : ℤ, |(x:ℝ)-y| ≤ X.width r →
        3/4 ≤ X.law.real (X.success 0 τ 0 (G.K*X.height r) x y) := by
  refine ⟨max 1 G.K,le_max_left _ _,fun r hr => ?_⟩
  obtain ⟨τ,hτ,hs⟩ := G.connect r hr
  refine ⟨τ,⟨hτ.1,hτ.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (zero_le_one.trans hr))⟩,fun x y hxy => ?_⟩
  rw [success_law G.line G.kernel]
  exact hs _ (by rwa [Int.cast_sub])

end GapSetup

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap ε r t S ρ : ℝ}

lemma steer_shrink (G : X.GapSetup ν cap) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s t : ℝ, 1 ≤ s → R*s ≤ t →
      ∀ m : ℝ, m ≤ max (G.K) G.D →
        m*X.height s ≤ ε*X.height t := by
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually
      (eventually_ge_atTop (max (G.K) G.D / ε)))).exists
  refine ⟨R,hR,?_⟩
  intro s t hs ht m hm
  have hs' := zero_lt_one.trans_le hs
  have hst := (le_mul_of_one_le_left hs'.le hR).trans ht
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hR) ((le_div_iff₀ hs').mpr ht)
    (by norm_num : (0:ℝ) ≤ 1/8)
  have hbound := (le_div_iff₀ (G.B_pos hs)).mp (hpow.trans (G.ratios s hs t hst).1)
  have hcoef := hm.trans ((div_le_iff₀' he).mp hR')
  refine (mul_le_mul_of_nonneg_right hcoef (G.B_pos hs).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound he.le

lemma steer_width (G : X.GapSetup ν cap) (hr : 1 ≤ r) (hS : 1 ≤ S) (ht : S*r = t)
    (hρ : 0 < ρ) (hsmall : ρ ≤ 1/(G.L*S)) :
    ρ*X.width t ≤ X.width r := by
  have hr' := zero_lt_one.trans_le hr
  have hrt := (le_mul_of_one_le_left hr'.le hS).trans_eq ht
  have hw := (G.ratios r hr t hrt).2.2
  rw [← (eq_div_iff hr'.ne').mpr ht] at hw
  have hh := (div_le_iff₀ (G.W_pos hr)).mp hw
  refine (mul_le_mul_of_nonneg_left hh hρ.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (G.W_pos hr).le
    ((le_div_iff₀ (mul_pos G.hL (zero_lt_one.trans_le hS))).mp hsmall)

end GapSetup

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma small_steer (G : X.GapSetup ν cap) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, ρ ∈ Ioc (0:ℝ) 1 ∧ ρ ≤ ε ∧ ∀ᶠ t : ℝ in atTop, ∃ τ ∈ Icc 0 t,
      (∀ x y : ℤ, |(x:ℝ)-y| ≤ ρ*X.width t →
        3/4 ≤ X.law.real (X.success 0 τ 0 (ε*X.height t) x y)) ∧
      (∫ z, |X.current τ 0 z| ∂ν.prod X.law) ≤ ε*X.height t := by
  obtain ⟨A,hA,hsteer⟩ := G.shorter_steer
  obtain ⟨R,hR,hshrink⟩ := G.steer_shrink he
  let S := R*A
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hR hA
  have hS' := zero_lt_one.trans_le hS
  let ρ := min 1 (min ε (1/(G.L*S)))
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min he (div_pos zero_lt_one (mul_pos G.hL hS')))
  refine ⟨ρ,⟨hρ,min_le_left _ _⟩,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop S] with t ht
  let r := t/S
  have hr : 1 ≤ r := (one_le_div hS').mpr ht
  have hrt : S*r = t := mul_div_cancel₀ t hS'.ne'
  obtain ⟨τ,hτ,hs⟩ := hsteer r hr
  have ha : R*(A*r) = t := (mul_assoc R A r).symm.trans hrt
  have hr' := le_mul_of_one_le_left (zero_le_one.trans hr) hA
  have hmul {s : ℝ} (h : s ≤ A*r) : R*s ≤ t :=
    (mul_le_mul_of_nonneg_left h (zero_le_one.trans hR)).trans_eq ha
  refine ⟨τ,⟨hτ.1,(le_mul_of_one_le_left hτ.1 hR).trans (hmul hτ.2)⟩,?_,?_⟩
  · intro x y hxy
    have hw := G.steer_width hr hS hrt hρ ((min_le_right _ _).trans (min_le_right _ _))
    have hb := hshrink r t hr (hmul hr') _ (le_max_left _ _)
    refine (hs x y (hxy.trans hw)).trans (measureReal_mono ?_)
    rintro ω ⟨q,hq,hq'⟩
    exact ⟨q,hq,(sub_le_sub_left hb _).trans hq'⟩
  · obtain ⟨hshort,hlong⟩ := G.stat.2
    rcases lt_or_ge τ 1 with h|h
    · have hu := G.B_one (t := 1) le_rfl
      exact ((hshort τ ⟨hτ.1,h⟩).trans (le_mul_of_one_le_right G.hD.le hu)).trans
        (hshrink 1 t le_rfl (hmul (hr.trans hr')) _ (le_max_right _ _))
    exact (hlong τ h).2.1.trans (hshrink τ t h (hmul hτ.2) _ (le_max_right _ _))

end GapSetup

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
