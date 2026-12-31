/-
Le Chen. A launch may be counted in the continuation or in the arrivals: proof of
`LaunchTranspose`, and what unit 1 gives for unit 10. Each entry of one array of totals is
bounded by an entry of the other; no finiteness is used, only the two bounds in the statement.
`BaseAtRing` then holds with no premise. `JumpSum` still needs `PassageExchange` (unit 9).
-/
module

public import TetrominoDeposition.Bar.TransposeTarget
public import TetrominoDeposition.Bar.Launch
public import TetrominoDeposition.Bar.RingStep
public import TetrominoDeposition.Bar.JumpSum

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Bar

theorem launchTranspose : LaunchTranspose := by
  intro σ ρ a P H h1 h2
  have k1 (y : ℤ) : P y + contArr σ ρ a H y ≤ Exchange.PriceIdentity.gSup P (contArr σ ρ a H) :=
    le_csSup h1 ⟨y, rfl⟩
  have k2 (y : ℤ) : launchArr σ ρ a P y + H y ≤
      Exchange.PriceIdentity.gSup (launchArr σ ρ a P) H := le_csSup h2 ⟨y, rfl⟩
  refine le_antisymm (csSup_le (range_nonempty _) ?_) (csSup_le (range_nonempty _) ?_)
  · rintro _ ⟨y, rfl⟩
    dsimp only
    by_cases hy : y = a
    · subst hy
      have move (z : ℤ) (hz : z = y-1 ∨ z = y+1) : P y + (H z + (ρ : WithBot ℝ)) ≤
          Exchange.PriceIdentity.gSup (launchArr σ ρ y P) H := by
        refine le_trans ?_ (k2 z)
        have h : launchArr σ ρ y P z = max (P z) (P y + (ρ : WithBot ℝ)) := by
          unfold launchArr
          rw [ite_eq_right (by omega), ite_eq_left hz]
        rw [h, add_comm (H z), ← add_assoc]
        exact add_le_add_left (le_max_right _ _) _
      rw [contArr, ite_eq_left rfl, ← max_add_add_left, ← max_add_add_left]
      refine max_le ?_ (max_le (move _ (.inl rfl)) (move _ (.inr rfl)))
      have h := k2 y
      rwa [launchArr, ite_eq_left rfl, add_right_comm, add_assoc] at h
    · rw [contArr, ite_eq_right hy]
      refine (add_le_add_left ?_ _).trans (k2 y)
      unfold launchArr
      rw [ite_eq_right hy]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
  · rintro _ ⟨y, rfl⟩
    dsimp only
    have ka := k1 a
    rw [contArr, ite_eq_left rfl, ← max_add_add_left, ← max_add_add_left, max_le_iff,
      max_le_iff] at ka
    have stayed (hy : y ≠ a) : P y + H y ≤
        Exchange.PriceIdentity.gSup P (contArr σ ρ a H) := by
      have h := k1 y
      rwa [contArr, ite_eq_right hy] at h
    unfold launchArr
    split_ifs with h3 h4
    · subst h3
      rw [add_right_comm, add_assoc]
      exact ka.1
    · rw [← max_add_add_right]
      refine max_le (stayed h3) ?_
      rw [add_right_comm, add_assoc]
      rcases h4 with rfl | rfl
      · exact ka.2.1
      · exact ka.2.2
    · exact stayed h3

/-- At a ring the shift comes first. -/
theorem baseAtRing : BaseAtRing := baseAtRing_of launchTranspose

/-- The sum of the jumps, given the exchange of two winning paths (unit 9). -/
theorem jumpSum_of_exchange (h : PassageExchange) : JumpSum :=
  jumpSum_of shiftLaunchLeft shiftLaunchRight totalLeft totalRight h

end TetrominoDeposition.Bar
