/-
Le Chen. First shared maximizing site in two backward searches. Book, Chapters 13, 14 and 15.
The comparison follows an idea that Chapter 13 credits to the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.BoundaryOrigins

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Y V : Pair} {Z : Board} {p : Race} {h : Profile ℝ}
  {i j k y : ℤ} {e : Bool} {x r s a δ : ℝ} {w : List Launch}

lemma from_center (Z : Board) (h : j = i-1 ∨ j = i+1) :
    Z i ≤ spread Z i true j := by
  rw [at_neighbor Z h]
  exact le_max_right _ _

lemma contact_tie (ha : Aligned Y V k) (ho : origins Y k (k+1) s 0)
    (hi : i = k ∧ j = k+1 ∨ i = k+1 ∧ j = k) :
    nextCut (score Y) k i true = j ∧
      (s:Value) ≤ spread V.right (imageSite k i) true (j+1) := by
  obtain ⟨hl,hr⟩ := ho.scores ha
  rw [add_zero] at hr
  have hw := hr.symm.trans_le ((ha.2 (k+1) (by omega)).score_eq.trans_le
    (ha.2 (k+1) (by omega)).2)
  rcases hi with ⟨e,f⟩|⟨e,f⟩ <;> subst i j
  · exact ⟨by simp [nextCut,hl,hr],hw.trans (spread_floor _ _ _ _)⟩
  · refine ⟨by simp [nextCut,hl,hr],hw.trans ?_⟩
    rw [imageSite,ite_eq_right (by omega)]
    exact from_center _ (Or.inl (by omega))

lemma contact_strict (ha : Aligned Y V k) (ho : origins Y k (k+1) s δ)
    (hd : 0 < δ) (hi : i = k ∧ j = k+1 ∨ i = k+1 ∧ j = k) :
    nextCut (score Y) k i true = j-1 ∧
      (s:Value) ≤ spread V.left (imageSite k i) true j := by
  obtain ⟨hl,hr⟩ := ho.scores ha
  have hw := hl.symm.trans_le ((ha.1 k le_rfl).score_eq.trans_le (ha.1 k le_rfl).2)
  have ht : score Y k < score Y (k+1) := by
    rw [hl,hr,WithBot.coe_lt_coe]
    exact lt_add_of_pos_right _ hd
  rcases hi with ⟨e,f⟩|⟨e,f⟩ <;> subst i j
  · refine ⟨by simp [nextCut,ht.not_ge],hw.trans ?_⟩
    rw [imageSite,ite_eq_left le_rfl]
    exact from_center _ (Or.inr rfl)
  · exact ⟨by simp [nextCut,ht],hw.trans (spread_floor _ _ _ _)⟩

end Competition

end TetrominoDeposition.Cell
