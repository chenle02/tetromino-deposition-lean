/-
Le Chen. Good starts from a bounded separation and a bounded loss. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChoiceTailBounds
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {c C u r l D ξ M : ℝ} {Z : Ω → ℤ}

lemma choice_good_start (h : LineInput.{v}) (hr : 0 ≤ r) (hD : 0 < D) (hl : 0 < l)
    (hc : 0 < c) (hC : 0 < C) (hM : 1 ≤ M) (ht : X.Tails c C u r l D ξ)
    (hm : AEMeasurable Z X.law)
    (hz : ∀ᵐ ω ∂X.law,
      (∃ x : ℤ, X.HasScore 0 r u x 0 ω (X.score 0 r u 0 ω) ∧ |(Z ω:ℝ)-x| ≤ M*(D/l)) ∧
      (∃ q, X.HasScore 0 r u (Z ω) 0 ω q ∧ X.score 0 r u 0 ω - M*D ≤ q)) :
    X.GoodStart (choiceRate c C M) (choiceCost c C M) u r D (D/l) Z := by
  have hZ : AEMeasurable (fun ω => (Z ω:ℝ)) X.law :=
    (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp_aemeasurable hm
  obtain ⟨hi,hf⟩ := choice_tail_mean hZ hc hM (div_pos hD hl)
    (choice_location h hr hD hl hM ht (Z := Z) (hz.mono fun _ hω => hω.1))
  refine ⟨hi,?_,?_⟩
  · filter_upwards [hz] with ω hω
    obtain ⟨q,hq,_⟩ := hω.2
    exact ⟨q,hq⟩
  intro z _
  refine choice_tail_units hc hC hM
    ((add_le_add measureReal_le_one measureReal_le_one).trans_eq (by norm_num)) ?_
  intro t ht' he
  rw [he]
  have hb := choice_reward h hr hD hM ht (Z := Z) (hz.mono fun _ hω => hω.2) ht'
  exact (add_le_add (hf t ht') hb).trans_eq (by ring)

end TetrominoDeposition.Ages.Diagram
