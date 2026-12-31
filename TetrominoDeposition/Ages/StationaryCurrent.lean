/-
Le Chen. Uniform moment control for all stationary currents through a horizon. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.StationaryCost
public import TetrominoDeposition.Ages.FlatPassFailure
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

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

variable {ν : Measure (Profile ℝ)} {ω : Ω} {i : ℤ} {q : ℝ}

lemma current_tail (h : LineInput.{v}) (hk : X.KernelInput)
    (hl : X.FlatLimit ν) (hv : X.Invariant ν)
    (ht : X.Tails k K 0 t l D 0) (hp : p ∈ Icc 0 t) (h₁ : 0 < l) (hD : 0 < D)
    (hH : 0 < H) (hb : ∀ i : ℤ, (∫ P, |P i| ∂ν) ≤ H*(D+|(i:ℝ)| * l))
    (z : ℝ) (hz : 1 ≤ z) :
    X.law.real {ω | z*((1+5*H)*D) < X.currentCost ν p ω} ≤ 3*K*Real.exp (-k*z) := by
  have hν := hl.1
  have hi : Integrable (fun z => max (-X.current p 0 z) 0) (ν.prod X.law) :=
    ((hv.2 p hp.1).2 0).1.neg.pos_part
  refine le_trans ?_ (flat_pass_failure h hk ht hp h₁ hD z hz)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hi.prod_left_ae,hk.1] with ω hi' hω hfail hwin
  obtain ⟨i,q,hs,hq,hx⟩ := hwin
  have hf := current_cost h hl hv hω.1 hω.2 hi' hs hq hD hz
  have ha := mul_le_mul_of_nonneg_left
    (add_le_add (le_mul_of_one_le_left hD.le hz) hx) hH.le
  change z*((1+5*H)*D) < X.currentCost ν p ω at hfail
  linarith only [hf,hb i,ha,hfail]

lemma stationary_current (h : LineInput.{v}) (hk : X.KernelInput)
    (hl : X.FlatLimit ν) (hv : X.Invariant ν) (hc : 0 < k)
    (ht : X.Tails k K 0 t l D 0) (hp : p ∈ Icc 0 t) (h₁ : 0 < l) (hD : 0 < D)
    (hH : 0 < H) (hb : ∀ i : ℤ, (∫ P, |P i| ∂ν) ≤ H*(D+|(i:ℝ)| * l)) :
    (∫ z, |X.current p 0 z| ∂ν.prod X.law) ≤
      2*tailMomentConstant k (3*K)*(1+5*H)*D := by
  obtain ⟨hi,he⟩ := current_abs hl hv hp.1
  have hn : ∀ᵐ ω ∂X.law, 0 ≤ X.currentCost ν p ω :=
    Eventually.of_forall fun _ => integral_nonneg fun _ => le_max_right _ _
  have ht' := current_tail h hk hl hv ht hp h₁ hD hH hb
  have hcost := (tail_moments hi.aemeasurable hn hc (by positivity) ht').2.2.1
  rw [he,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hcost zero_le_two

end Diagram

end TetrominoDeposition.Ages
