/-
Read the already defined max-plus update as inequalities on individual
piece cells. This calculation only uses the relative heights.
-/
module

public import TetrominoDeposition.Landing.Offsets

@[expose] public section
noncomputable section

open Function Set TetrominoDeposition.Graphical

namespace TetrominoDeposition.Landing

variable {g : Mark} {j c : ℤ} {r : ℕ}

lemma support_le (g : Mark) (h : Profile ℕ) (hp : (j,r) ∈ piece g.1) :
    h j ≤ landing g h + r :=
  cand_le h (in_range g hp (by simp)) (support_cost g hp)

/-- A side internal to the piece already satisfies the stronger vertical bound. -/
lemma neighbour_le (h : Profile ℕ) (he : g.2 = true)
    (hp : (j,r) ∈ piece g.1) (ha : |j-c| = 1) : h c ≤ landing g h + (r+1) := by
  by_cases hn : (c,r) ∈ piece g.1
  · exact (support_le g h hn).trans (Nat.le_succ _)
  exact cand_le h (in_range g hp ha.le) (lateral_cost he hp ha hn)

lemma attaining_cell (g : Mark) (h : Profile ℕ) :
    ∃ j r, (j,r) ∈ piece g.1 ∧
      (h j = landing g h + r ∨ (g.2 = true ∧
        ∃ c : ℤ, |j-c| = 1 ∧ h c = landing g h + r + 1)) := by
  obtain ⟨c, hc, he⟩ := signed_max g h
  rcases cost_source (cost_attained hc) with hp | ⟨he', j, r, hp, ha, _, hd⟩
  · exact ⟨c, cost g c, hp, .inl (by omega)⟩
  · exact ⟨j, r, hp, .inr ⟨he', c, ha, by omega⟩⟩

lemma cell_S :
    readers (19,false) = {0} ∧ weight (19,false) 0 0 = 1 := by
  decide

lemma cell_E :
    readers (19,true) = {-1,0,1} ∧ weight (19,true) 0 (-1) = 0 ∧
    weight (19,true) 0 0 = 1 ∧ weight (19,true) 0 1 = 0 := by
  decide

end TetrominoDeposition.Landing
