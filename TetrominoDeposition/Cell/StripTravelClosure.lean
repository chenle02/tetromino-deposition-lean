/-
Le Chen. Strip counts and travel along a chain of pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTravelCount
public import TetrominoDeposition.Cell.StripTravelTotal
public import TetrominoDeposition.Cell.StripTravelCuts
public import TetrominoDeposition.Cell.StripTravelSteps

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord

open StripTravel

/-- Count visited strips and bound the total variation of any selected list. -/
theorem stripTravel : StripTravel := by
  intro n W w hw hwW Z y d E h
  have hW := hw.trans_le hwW
  refine ⟨fun i => count hW (h i).2.2.2.1 (h i).2.2.2.2,
    total hw hwW (fun i => (h i).1), ?_⟩
  intro j f hf x hx
  apply travel (a := fun k => label W (y k)) _ hf
  · intro i
    obtain ⟨_,hp,hq,hd,he⟩ := h (f i)
    exact cuts hW hp hq hd (he _ (hx i))
  · intro i
    obtain ⟨_,hp,hq,hd,_⟩ := h i
    exact distance hW (label_mem hW _) (hd _ hq _ hp)

end TetrominoDeposition.Cell
