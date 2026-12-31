/-
Le Chen. Counting marked lists with bounded travel. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripListsCode

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripLists

variable {n j K L : ℕ}

lemma unique : InjOn encode (stripLists n j K L) := by
  intro q hq p hp h
  have h₁ := congrArg (fun r => r.1.1) h
  have h₂ := congrArg (fun r => r.1.2) h
  have h₃ := congrArg Prod.snd h
  exact Prod.ext (same_image hq.1 hp.1 h₁)
    (recover h₂ (same_image (position_strict q.2) (position_strict p.2) h₃))

lemma count (n j K L : ℕ) :
    (stripLists n j K L).Finite ∧
    (stripLists n j K L).ncard ≤
      n.choose (j+1) * (2*K+1) * (2*L+(j+1)).choose (j+1) := by
  have hf := (records n j K L).finite_toSet
  refine ⟨hf.of_injOn fits unique, (ncard_le_ncard_of_injOn encode fits unique hf).trans_eq ?_⟩
  have hk : (shifts K).card = 2*K+1 := by
    rw [shifts,Int.card_Icc]
    omega
  rw [ncard_coe_finset]
  simp only [records,Finset.card_product,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin,hk,Finset.card_range]

end StripLists

end TetrominoDeposition.Cell
