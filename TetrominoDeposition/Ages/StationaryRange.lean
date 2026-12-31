/-
Le Chen. The range of every flat winner through every real cut. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PrefixLeaves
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

variable {W b ζ τ Z V J U : ℝ} {x y : ℤ}

theorem stationary_range (hc : 0 < k) (hK : 0 < K) (hb : 0 < b) (hL : 0 < L)
    (ha : 0 < a) (hcap : 0 < cap) (hz : 0 < ζ) (c C γ M R : ℝ) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω},
      LineInput.{v} → X.KernelInput → X.ScoreBounds a c C → X.SpeedInput a γ M →
      X.Horizons a (1/8) cap k K → X.FlatRatios cap ζ R b L →
      ∀ {e E : ℝ}, e ≤ d → D ≤ E → ∀ t : ℝ, 1 ≤ t → ∀ z : ℝ, 1 ≤ z →
        X.law.real (X.leaves t (E*z*X.width 0 (1/8) cap t)) ≤ E*Real.exp (-e*z) := by
  obtain ⟨V,hV,hp⟩ := prefix_bound.{v} hc hK hb hL ha hcap hz c C γ M R
  obtain ⟨j,U,hj,hU,hg⟩ := prefix_cover.{v} hc hV
  refine ⟨min j k,4*(U+2*K),by positivity,by positivity,?_⟩
  intro Ω _ X h hk hs hv hh hf e E he hE t ht z hZ
  have hu : |(0:ℝ)| ≤ a := by simpa only [abs_zero] using ha.le
  have ht' := zero_lt_one.trans_le ht
  have hB := envelope_pos (θ := 1/8) hs hu ht
  have hH : 0 < X.slope 0 (1/8) cap t := cutoff_pos hv hcap ht' hB 0
  have hpre := hg hH hB (hp h hk hs hv hh hf t ht) z hZ
  obtain ⟨l,D,_,hD,hl,_,hd,_,htail,_⟩ := flat_terminal hs ha hh ht
  refine (prefix_leaves htail ht'.le hH hB hl hd hD hZ hE hpre).trans ?_
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp he
  have h₀ := zero_le_one.trans hZ
  have hm {x : ℝ} (hx : e ≤ x) : Real.exp (-x*z) ≤ Real.exp (-e*z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx) h₀)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hm he₁) hU.le)
    (mul_le_mul_of_nonneg_left (hm he₂) (by positivity))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hE,hK,hU]) (Real.exp_pos _).le

end Diagram

end TetrominoDeposition.Ages
