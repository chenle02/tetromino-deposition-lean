/-
Le Chen. The success event for a pair is the union for the two singletons. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairTransfer

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

theorem pairInsertion : PairInsertion := by
  intro L a ha v f g s u w F
  unfold F
  refine ⟨fun h => ⟨wins_insert a h,wins_insert (duplicate a) h⟩,
    ⟨wins_delete_unused (a := a) ha,?_⟩⟩
  rintro (h | h)
  · have h₁ : wins v f g s ((u ++ [a]) ++ w) := by simpa [List.append_assoc] using h
    have he := wins_insert (u := u ++ [a]) (w := w) (duplicate a) h₁
    simpa [List.append_assoc] using he
  · have h₂ : wins v f g s (u ++ ([duplicate a] ++ w)) := by simpa [List.append_assoc] using h
    have he := wins_insert (u := u) (w := [duplicate a] ++ w) a h₂
    simpa [List.append_assoc] using he

end TetrominoDeposition.Ring
