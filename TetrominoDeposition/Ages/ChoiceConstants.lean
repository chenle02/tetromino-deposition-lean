/-
Le Chen. Uniform constants for the two separated starts. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PairProbability
public import TetrominoDeposition.Ages.ChoicePair
public import TetrominoDeposition.Ages.ChoiceTail
public import TetrominoDeposition.Ages.ChoiceWeaken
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

lemma choice_constants {η L c C : ℝ} (hη : 0 < η) (hL : 1 ≤ L) (hc : 0 < c) (hC : 0 < C) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ k ≤ c ∧ C ≤ K ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) {u r D l ξ J : ℝ},
      LineInput.{v} → X.KernelInput → X.Tails c C u r l D ξ →
      0 < l → 0 ≤ r → 0 < D → 1 ≤ D/l → 1 ≤ J →
      η/2 < X.law.real {ω | J*D/2 < X.tiltGain u r (L*l) ω} →
      X.TwoStarts k K u r D (D/l) := by
  have hl := zero_lt_one.trans_le hL
  let t := max 1 (96*C/η/c)
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have ht₀ : 96*C ≤ η * (c*t) := by
    have he := (div_le_iff₀ hc).mp (show 96*C/η/c ≤ t from le_max_right _ _)
    linarith only [(div_le_iff₀ hη).mp he]
  have hexp : 6*C*Real.exp (-c*t) ≤ η/16 := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [ht₀,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*t)) hη.le,hη]
  let R := 6*(4*t)+3
  let M := max (L*R) (L*R/(η/16))
  have h₁ : L*R ≤ M := le_max_left _ _
  have h₂ : L*R ≤ M*(η/16) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hM : 1 ≤ M := (one_le_mul_of_one_le_of_one_le hL
    (show 1 ≤ R by unfold R; linarith only [ht])).trans h₁
  let k := min c (min (choiceRate c C M) (η/4 * (1/(4*L))))
  let K := max C (max (choiceCost c C M) M)
  have hk : 0 < k := lt_min hc (lt_min (choiceRate_pos hc C hM) (by positivity))
  have hK : C ≤ K := le_max_left _ _
  refine ⟨k,K,hk,hC.trans_le hK,min_le_left _ _,hK,?_⟩
  intro Ω _ X u r D l ξ J h hk' htails hℓ hr hD hw hJ hg
  have hp := pair_probability h hk' htails hℓ hr hD hw hL hJ ht hexp h₁ h₂ hg
  refine choice_pair hk' hr (by positivity) (by positivity) hM hD (div_pos hD hℓ)
    hp hk ((le_max_right _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) ?_
  intro Z hz hb
  exact (choice_good_start h hr hD hℓ hc hC hM htails hz hb).weaken
    ((min_le_right _ _).trans (min_le_left _ _)) (choiceCost_pos c hC M).le
    ((le_max_left _ _).trans (le_max_right _ _))

end Diagram

end TetrominoDeposition.Ages
