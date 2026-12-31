/-
Le Chen. Visits of the chosen maximizing word on a regular grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripPathGrid

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripPath

/-- Cut a single maximizing word before considering any forbidden strips. -/
theorem stripPath : StripPath := by
  intro n b T s j u l ht hl hp
  change Route n (marks b) 0 0 (Ioc 0 T) l (0 + l.sum) (l.count 0:ℤ) at hl
  obtain ⟨X,Q,h,hx,hq,hy,hd⟩ := sections hl
  refine ⟨_,_,grid ht h hx hq hy hd hp, ?_⟩
  intro i hi ν W a r t hv
  have he : t ≤ T := (times (Nat.succ_le_iff.mpr hi) s).trans_eq ht.symm
  have hr : r ≤ t := times (Nat.le_succ i) s
  exact position hl he (h _ (hr.trans he)) (h _ he) hv

end TetrominoDeposition.Cell
