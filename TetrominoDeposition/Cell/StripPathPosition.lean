/-
Le Chen. Visits of the chosen maximizing word on a regular grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripPathAvoid

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripPath

variable {n : Counts} {b : Bits} {s t r T : Time} {w : Set Time}
  {x y z a d q : ℤ} {l cs : List ℤ}

lemma position (h : Route n (marks b) 0 0 (Ioc 0 T) l x q)
    (ht : t ≤ T) (hs : upper n b T l s y a) (he : upper n b T l t z d)
    {ν : ℝ} {W : ℕ} {i : ℤ}
    (hv : ¬ avoids (stripTimes T s t ν W i) n b true T 0 l) :
    ∃ p ∈ piecePositions n (marks b) T ν s t y z (a-d),
      p ∈ Ico ((i:ℝ)*W) (((i:ℝ)+1)*W) := by
  by_contra hn
  apply hv
  refine safe h (fun _ h₀ => (not_lt_of_ge bot_le) h₀.1.1) ?_
  intro r hr j k hu m hm hf
  have h₁ := section_weight hf.1.1.le hr.2 hs hu
  have h₂ := section_weight hf.1.2 ht hu he
  refine hn ⟨relativeSite T ν r m, ⟨r,⟨hf.1.1.le,hf.1.2⟩,j,a-k,h₁,k-d,h₂,
    by omega,?_⟩,hf.2⟩
  have heq : relativeSite T ν r m - relativeSite T ν r j = (m:ℝ)-j := by
    unfold relativeSite
    ring
  rw [heq]
  exact_mod_cast hm

end StripPath

end TetrominoDeposition.Cell
