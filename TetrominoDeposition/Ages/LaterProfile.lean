/-
Le Chen. Uniform control at every later time and deterministic centre. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ConeSteer
public import TetrominoDeposition.Ages.FractionScale
public import TetrominoDeposition.Ages.ConeParams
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

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β ε Q : ℝ}

def LaterProfile (X : Diagram Ω) (a θ cap k K Q ε β U : ℝ) : Prop :=
  ∀ {u T P r : ℝ}, |u| ≤ a → X.OneHorizon k K u θ cap T → X.Admissible u θ cap T P →
    r ∈ Icc 1 T → X.budget u θ T P r ≤ Q*r → U ≤ X.budget u θ T P r →
    ∀ t : ℝ, r ≤ t → X.fluct t u ≤ X.budget u θ T P r/U → ∀ m : ℝ,
      X.law.real (X.cone u t m (ε*X.budget u θ T P r)
        (β*X.localSlope u θ cap T P r)) ≤ ε

lemma later_profile {α : unitInterval} (hi : AgeInput.{v} α a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4))
    (hQ : 1 ≤ Q) (he : 0 < ε) (hb : β ∈ Ioc (0:ℝ) (1/4)) :
    ∃ U : ℝ, 1 ≤ U ∧ AtFraction.{v} α fun X => X.LaterProfile a θ cap k K Q ε β U := by
  obtain ⟨A,B,hA,hB,hf⟩ := last_intervals hi ha hcap hc hK θ
  obtain ⟨n,U,hn,hU,hn'⟩ := cone_params hθ.1 he hb.1 hA hB hK hQ
  obtain ⟨⟨h,_,_,_,_,hs⟩,_,_,_,_,hv⟩ := hi
  refine ⟨U,hU,?_⟩
  intro Ω _ X hx u T P r hu ho had hr hq hU' t ht hF m
  obtain ⟨hk,_,hs'⟩ := hs Ω X hx
  have hv' := (hv Ω X hx).2.1
  have hp := zero_lt_one.trans_le hr.1
  have hD := zero_lt_one.trans_le (hU.trans hU')
  have hnr := (hn' hp hD one_pos hD hq hU' rfl (by
    rw [one_mul]; exact le_mul_of_one_le_left hD.le (by exact_mod_cast hn)) hF).1
  obtain ⟨hr',_,he',_,hl',hw,_⟩ := fraction_scales hs' hv' hu hcap.1 hθ had.1 hr hn hnr
  have hl := (ho P had.1 r hr).1
  obtain ⟨hd,hl₁,_,_,hw',_⟩ := local_scales (θ := θ) hs' hv' hu hcap.1 had.1 hr'
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := hn' hp hD hl hw' hq hU' he' hw hF
  have hst := ((ho P had.1 _ hr').2.2.2.2.2 had).2.2
  have hβ := mul_le_mul_of_nonneg_right hb.2 hl.le
  have h' := cone_bound h hk hs' hu hl₁ (zero_lt_one.trans_le hd) hA hB
    (div_pos (mul_pos he hD) (by norm_num)) (mul_pos hb.1 hl)
    (by linarith only [hβ,hl',hl]) hst (hf Ω X hx hu ho had hr') (h₁.trans ht) h₂ h₃ h₄ m
  rwa [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)] at h'

end Diagram

end TetrominoDeposition.Ages
