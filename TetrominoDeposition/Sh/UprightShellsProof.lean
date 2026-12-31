/-
Le Chen. T:sh-order, I10g. P:sh-bar-count IV.2 and P:tt-shells. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofLaws
public import TetrominoDeposition.Sh.UprightShellsProofPaths

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Sh

open Shells Shells.Variables

universe u

/-- The smaller cone from I11a uses deterministic duality on the given
scale. This avoids an extra call to the full support estimate. -/
theorem Upright.Swaps.of_slab (paths : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ}
    (hg : Dual.Standing S g) (hc : Upright.SlabCosts.{u} S g) :
    Upright.Swaps.Estimates.{u} S (g 0) := by
  intro d e p hd hde _
  obtain ⟨s⟩ := BarSwap.shift_exists.{u}
  obtain ⟨B₀,hB,h⟩ := BarSwap.suite s paths hg hc
  obtain ⟨J,hJ,ratio⟩ := large_J hg.physical B₀
  obtain ⟨ε,hε,hε',tol⟩ := small_eps hJ
  obtain ⟨F,C,m,E,hF,tests⟩ := h ε hε hε'
  obtain ⟨ρ₀,hρ₀,usable⟩ := BarSwap.usable_of_slab (E := E) hg.physical hF hg.even
    tests.1 tests.2.1 (fun X _ => CuttingPlanarity.cutting X) hd hB hJ ratio hε hε' tol p
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ hρ'
  exact ⟨reader S.B E, BarSwap.certified S (g 0) F ε C m E,
    tests.laws hρ hd hde, (usable ρ hρ hρ').paths hd e⟩

/-- The statement retains the nonnegative speed and I11a support hypotheses. The implication above
already works without them. -/
theorem uprightShells : UprightShells.{u} := by
  intro paths S g hg _ _ hc
  exact Upright.Swaps.of_slab paths hg hc

end TetrominoDeposition.Sh
