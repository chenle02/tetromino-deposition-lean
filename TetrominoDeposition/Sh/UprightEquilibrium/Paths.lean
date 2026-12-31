/- Le Chen. I2, L:sh-i2. Adapted from Sh/AnchorRayPaths for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Rays.Paths.Mean
public import TetrominoDeposition.Sh.UprightEquilibrium.Rays.Paths.Strip

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set

namespace TetrominoDeposition.Sh.Upright.Equilibrium

open Rays

/-- The mean clauses and the three winning paths. The proof uses strengthened
forms of the D1 estimates on intervals of length M D(T). -/
theorem barRayPaths.{u} : BarRayPaths.{u} := by
  intro hg Ω _ P _ N h l r b ν η hp htail
  obtain ⟨B,F⟩ := Tail.facts h hg hp
  have hη := hp.pos
  have line (θ : ℝ) (hθ : |θ| ≤ η) :
      Growth.speed P N (b + θ) = Growth.speed P N b + ν * θ := by
    obtain ⟨lo,hi⟩ := abs_le.mp hθ
    rw [hp.line (b + θ) ⟨by linarith [hp.left],by linarith [hp.right]⟩]; ring
  obtain ⟨C,T₀,hC,_,use⟩ := Strip.strip F htail line
  refine ⟨fun s hs => (F.growth s hs).1,Strip.mean_continuous h b F.ints,
    Strip.mean_unbounded h hg b,Mix.ZeroPaths.growth_small F.growth,C,hC,
    eventually_atTop.mpr ⟨T₀,fun T hT θ hθ => use T hT θ ?_⟩⟩
  rcases hθ with rfl | rfl | rfl
  · rw [abs_zero]; linarith
  · rw [abs_of_pos (by linarith)]
  · rw [abs_neg, abs_of_pos (by linarith)]

end TetrominoDeposition.Sh.Upright.Equilibrium
