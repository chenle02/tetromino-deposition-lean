/-
Le Chen. Uniform control of prefix scores over a spatial interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PrefixStop
public import TetrominoDeposition.Ages.PrefixTerminal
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

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

variable {ν : Measure (Profile ℝ)} {ω : Ω} {i : ℤ} {q : ℝ}

variable {W b ζ τ Z V J U : ℝ} {x y : ℤ}

lemma prefix_bound (hc : 0 < k) (hK : 0 < K) (hb : 0 < b) (hL : 0 < L)
    (ha : 0 < a) (hcap : 0 < cap) (hz : 0 < ζ) (c C γ M R : ℝ) :
    ∃ V : ℝ, 0 < V ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω},
      LineInput.{v} → X.KernelInput → X.ScoreBounds a c C → X.SpeedInput a γ M →
      X.Horizons a (1/8) cap k K → X.FlatRatios cap ζ R b L →
      ∀ t : ℝ, 1 ≤ t → ∀ (F : Finset ℤ) (y : ℤ),
      (∀ i ∈ F, |(i:ℝ)-y| ≤ X.width 0 (1/8) cap t) → ∀ z : ℝ, 1 ≤ z →
      X.law.real (X.prefixExcess t (V*z*X.envelope 0 (1/8) t) F) ≤ V*Real.exp (-k*z) := by
  obtain ⟨Z,A,hZ,he,hA,hw⟩ := prefix_parameters hc hK hb
  let U := prefixCost K L A Z
  let V := max (4*K) (U+K*(L*prefixTime K A))
  have hV : 4*K ≤ V := le_max_left _ _
  have ha' := zero_lt_one.trans_le hA
  have hz' := zero_lt_one.trans_le hZ
  have hU : 0 ≤ U := by unfold U prefixCost; positivity
  refine ⟨V,lt_of_lt_of_le (by positivity) hV,?_⟩
  intro Ω _ X h hk hs hv hh hf t ht F y hy z h₁
  obtain ⟨T,Q,htT,hT,hq,hlink⟩ := prefix_extension h hk hs hv ha hcap hh hf hz hK hL
    hZ he hA hw ht
  have hstop := prefix_stop h hk (zero_le_one.trans ht) htT F y
    (V*z*X.envelope 0 (1/8) t) Q (fun s hs i hi => hlink s hs i y (hy i hi))
  have htail := prefix_terminal h hk hs ha hh hf hz hK hL ht htT hT hq hU
    (show U+K*(L*prefixTime K A) ≤ V from le_max_right _ _) h₁ y
  refine hstop.trans ((mul_le_mul_of_nonneg_left htail zero_le_two).trans ?_)
  rw [← mul_assoc,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_right hV (Real.exp_pos _).le

end Diagram

end TetrominoDeposition.Ages
