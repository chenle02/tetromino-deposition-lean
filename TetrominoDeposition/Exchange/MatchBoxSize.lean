/-
Le Chen. The size D of the box after the line bound Dc and the radius K, in the order that
has no circle: a first triple (K,A₁) of test 1 bounds the pieces below, this gives the cost
allowance A₂ of `carry`, a second triple (K,A₂) bounds their range, and D exceeds it. All
of this comes from E, before the separation, the filling and the tolerances.
-/
module

public import TetrominoDeposition.Exchange.MatchOffsets

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Exchange.Match

/-- A₂ covers every cost C+L₁ of `single_upper` with C ≤ 2Dc+8, and L₁, L₂ are the bounds of the
two triples. The box D exceeds the sites Dc+1 of the lines by more than 1, as `Adds` asks,
and twice the ranges L₂ and L₀ of the pieces, as the region between the windows is D/2. -/
theorem choose_box (E : Bounds) {Dc K A₁ : ℝ} (hDc : 2 ≤ Dc) (hK : 1 ≤ K) (hA : 1 ≤ A₁)
    (K₀ A₀ : ℝ) : ∃ A₂ D₁ : ℝ, A₂ = 2*Dc+8+E.bound K A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ D₁ ∧ Dc+3 ≤ D₁ ∧
      ∀ D, D₁ ≤ D → 2*E.bound K A₂ < D ∧ 2*E.bound K₀ A₀ < D ∧ Dc+2 < D := by
  have h1 := E.one_le hK hA
  refine ⟨_,max (Dc+3) (max (2*E.bound K (2*Dc+8+E.bound K A₁)+1) (2*E.bound K₀ A₀+1)),rfl,
    by linarith,le_trans (by linarith) (le_max_left _ _),le_max_left _ _,fun D hD => ?_⟩
  obtain ⟨h2,h3⟩ := max_le_iff.mp hD
  obtain ⟨h4,h5⟩ := max_le_iff.mp h3
  exact ⟨by linarith,by linarith,by linarith⟩

end TetrominoDeposition.Exchange.Match
