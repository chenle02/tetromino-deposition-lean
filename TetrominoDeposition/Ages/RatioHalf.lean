/-
Le Chen. A single scale with sublinear envelope growth for all flat ages. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RatioImprove
public import TetrominoDeposition.Ages.RatioPlateau
public import TetrominoDeposition.Ages.RatioGain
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

lemma ratio_half (hK : 1 ≤ K) (ha : 0 < a) (c C : ℝ) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω},
      LineInput.{v} → X.KernelInput → X.ScoreBounds a c C → X.FlatThrough K →
      ∀ t : ℝ, 1 ≤ t → X.envelope 0 (1/8) (R*t) ≤ R*X.envelope 0 (1/8) t/2 := by
  have hK' := zero_lt_one.trans_le hK
  have hK'' : 1 ≤ 1+4*K := le_add_of_nonneg_right (by positivity)
  obtain ⟨ε,he,D₀,hD₀,hi⟩ := ratio_improve.{v} hK'' a c C ha
  let D := max D₀ ((4*(K*(1+4*K))+8*K)/(ε/2))
  have hD : 2 ≤ D := hD₀.trans (le_max_left _ _)
  have hd := zero_lt_two.trans_le hD
  have he' : 4*(K*(1+4*K))/D+2*(ε/4+4*K/D) ≤ ε := by
    have h₁ : (4*(K*(1+4*K))+8*K)/(ε/2) ≤ D := le_max_right _ _
    have h₂ := (div_le_iff₀ hd).mpr ((div_le_iff₀' (half_pos he)).mp h₁)
    simp only [div_eq_mul_inv] at h₂ ⊢
    linarith only [h₂]
  obtain ⟨U,hU,hp⟩ := ratio_plateau hK (by positivity : 0 < ε/4) hD
  obtain ⟨R,hR,hhalf⟩ := hi D (le_max_left _ _) U hU
  refine ⟨R,hR,?_⟩
  intro Ω _ X h hk hs hf
  refine hhalf hs (ratio_linear h hk hs ha hK' hf) ?_
  intro t ht
  have ht₀ := zero_lt_one.trans_le ht
  have hu : |(0:ℝ)| ≤ a := (abs_zero (α := ℝ)).le.trans ha.le
  have hB := envelope_pos (θ := 1/8) hs hu ht
  let f := fun s => s*X.speed 0-X.mean s 0
  have hn (s : ℝ) (h₁ : 0 ≤ s) : 0 ≤ f s := sub_nonneg.mpr
    (((hs.1 0 (hu.trans (le_add_of_nonneg_right zero_le_one))).1 s h₁).2.1)
  have hadd (p r : ℝ) (h₁ : 0 ≤ p) (h₂ : 0 ≤ r) : f (p+r) ≤ f p + f r := by
    unfold f
    linarith only [flat_mean_add h hk h₁ h₂]
  obtain ⟨m,hm,hm',hl⟩ := hp f ht₀ hB hn hadd (fun s hs' =>
    (flat_deficit_short h s).trans (ratio_short h hk hf ht hs'))
  refine ⟨m,hm,hm',?_⟩
  intro l hl₁ hl₂
  have hm₀ := zero_lt_one.trans_le hm
  have hl₀ := lt_of_lt_of_le (by positivity) hl₁
  exact (ratio_gain h hk hs ha hK' hf hD hm ht hl₁ (hl l hl₁ hl₂)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' (by positivity)) hB.le)

end Diagram

end TetrominoDeposition.Ages
