/-
Le Chen. From a small change in deficit to a small fluctuation. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RatioSquare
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

lemma ratio_gain {ε : ℝ} (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : X.ScoreBounds a c C) (ha : 0 < a) (hK : 0 < K) (hf : X.FlatThrough K)
    (hD : 2 ≤ D) (hm : 1 ≤ m) (ht : 1 ≤ t) (hl : D^2*m*t ≤ l)
    (he : ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r ≤ m*t → l = n*(m*t)+r →
      n*((m*t)*X.speed 0-X.mean (m*t) 0) + (r*X.speed 0-X.mean r 0) -
        (l*X.speed 0-X.mean l 0) ≤ ε*(l/t)*X.envelope 0 (1/8) t) :
    X.fluct l 0 ≤ (4*(K*(1+4*K))/D+2*ε)*(l/t)*X.envelope 0 (1/8) t := by
  have hu : |(0:ℝ)| ≤ a := (abs_zero (α := ℝ)).le.trans ha.le
  have ht₀ := zero_lt_one.trans_le ht
  have hm₀ := zero_lt_one.trans_le hm
  have hd := zero_lt_two.trans_le hD
  have ht' := le_mul_of_one_le_left ht₀.le hm
  have ht'' := ht.trans ht'
  have hpos := zero_lt_one.trans_le ht''
  have hb := envelope_pos (θ := 1/8) hs hu ht
  have hl' := le_trans (by positivity : 0 ≤ D^2*m*t) hl
  obtain ⟨n,r,hr,hr',hel,hn⟩ := ratio_remainder hpos hl'
  have hlin := ratio_linear h hk hs ha hK hf t (m*t) ht ht'
  rw [mul_div_cancel_right₀ _ ht₀.ne'] at hlin
  have hv (p : ℝ) (hp : p ∈ Icc 0 (m*t)) :
      Var[X.score 0 p 0 0; X.law] ≤ (K*(1+4*K)*m*X.envelope 0 (1/8) t)^2 := by
    have hpos' := envelope_pos (θ := 1/8) hs hu ht''
    refine (hf _ ht'' _ hp).2.2.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact (mul_le_mul_of_nonneg_left hlin hK.le).trans_eq (by ring)
  have hv' := ratio_square hD (by positivity : 0 < K*(1+4*K)) hm ht₀ hb hl hn
    (hv _ ⟨hpos.le,le_rfl⟩) (hv r ⟨hr,hr'⟩)
  have hcost := flat_fluct_join h hk hpos.le hr hf.second n
  rw [← hel] at hcost
  have hmean := he n r hr hr' hel
  have hsum : l*X.speed 0 = (n*(m*t)+r)*X.speed 0 := congrArg (· * X.speed 0) hel
  rw [div_eq_mul_inv _ D] at hv' ⊢
  linarith only [hcost,hv',hmean,hsum]

end Diagram

end TetrominoDeposition.Ages
