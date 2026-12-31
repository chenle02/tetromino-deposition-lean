/-
Le Chen. Uniform gradient comparison for every pair of ages. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TrialAverage
public import TetrominoDeposition.Ages.GradientReduce
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T r z γ M L θ cap H k K B P : ℝ} {N : ℕ} {x y : ℤ} {ω : Ω}

theorem compare_gradient {α : unitInterval} (hi : AgeInput.{v} α a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hL : 1 ≤ L) :
    ∃ R : ℝ, 0 < R ∧ AtFraction.{v} α fun X => ∀ {u T : ℝ}, |u| ≤ a → 1 ≤ T →
      X.OneHorizon k K u θ cap T → X.Multiplier L u θ cap T → ∀ t : ℝ, T ≤ t →
        X.ageDistance u t T ≤ R*X.slope u θ cap T := by
  obtain ⟨b,D,hb,hD,hcom⟩ := common_bound hi ha hcap hc hK hθ hL
  obtain ⟨h,c,C,hc',hC,hs⟩ := hi.1
  obtain ⟨M,_,hM,_,hv⟩ := hi.2
  have hc₀ := hcap.1
  let W := k/4*((1+C)/cap+1)
  have hW : 0 < W := by unfold W; positivity
  obtain ⟨A,hA,htrial⟩ := trial_average.{v} hc' hC hM hW hb hD a θ
  obtain ⟨S,hS⟩ := eventually_atTop.1 (hcom.and htrial)
  have hL' := zero_lt_one.trans_le hL
  refine ⟨max ((4*L+2*A)/(k/8)) (2*M*(1/cap+S)),lt_max_of_lt_left (by positivity),?_⟩
  intro Ω _ X hx u T hu hT ho hm t ht
  obtain ⟨hk,_,hs'⟩ := hs Ω X hx
  obtain ⟨_,hv',hg⟩ := hv Ω X hx
  have hh : 0 < X.slope u θ cap T :=
    cutoff_pos hv' hc₀ (zero_lt_one.trans_le hT) (envelope_pos hs' hu hT) u
  rcases le_total T S with ht'|ht'
  · exact (small_gradient h hs' hv' hg hu hc₀ hθ.1 hT ht ht').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
  obtain ⟨h₁,h₂⟩ := hS T ht'
  obtain ⟨N,hN,hl,hu',hbound⟩ := h₁ Ω X hx u hu ho hm
  have hN' : (N:ℝ) ≤ W*T := by
    unfold W
    rw [mul_assoc]
    exact hu'.trans (mul_le_mul_of_nonneg_left (width_linear hs' hv' hu hc₀ hθ.2 hT)
      (by positivity))
  have he := (Real.one_le_rpow hT hθ.1.le).trans (envelope_lower hs' hu hT)
  have hd := h₂ h hk hs' hg hu hT hN hN' he hbound
  exact (gradient_reduce h hs' hv' hg hu hT ht hc₀ hc hl hm hd).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)

end Diagram

end TetrominoDeposition.Ages
