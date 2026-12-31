/-
Le Chen. T:line-variance (c), the backward search. Book, Chapter 13, passage weights in arbitrary
sufficiently large windows.
-/
module

public import TetrominoDeposition.EveryJar.Race.Local
public import TetrominoDeposition.EveryJar.Race.Routes
public import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter

namespace TetrominoDeposition.EveryJar.Race

open Graphical Cell Cell.Competition

/-- The full record and its restriction have the same routes from y. Thus
the search reads both finite passage scores and absence of a passage. -/
theorem word : WordSearch := by
  intro n hn b s t hst x y
  filter_upwards [eventual_routes hn hst b y] with Λ hc J hj
  have hs := search_exact hn (hj.window hn.1) (point_exact y) b
  apply le_antisymm
  · by_cases h : jarSearch (jarPoint y 0) (jarLetters b J) x = ⊥
    · exact h.le.trans bot_le
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp h
    obtain ⟨i, u, cs, q, ⟨rfl, rfl⟩, hr, rfl⟩ := hs.2 x v hv.symm
    rw [zero_add] at hv
    exact hv.symm.le.trans (best_weight hn hst ⟨cs, (hc cs x q).mp hr⟩)
  · by_cases h : passage n b s t x y = ⊥
    · exact h.le.trans bot_le
    obtain ⟨q, hq, cs, hr⟩ := optimal_weight hn hst h
    exact hq.le.trans (hs.1 x q ⟨y, 0, cs, q, ⟨rfl, rfl⟩,
      (hc cs x q).mpr hr, (zero_add q).symm⟩)

end TetrominoDeposition.EveryJar.Race
