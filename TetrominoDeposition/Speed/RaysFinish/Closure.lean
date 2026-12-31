/-
Le Chen. The affine-ray implication at a fixed positive sticky fraction. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysFinish.Exclude
public import TetrominoDeposition.Speed.RaysAssembly.Barrier
public import TetrominoDeposition.Speed.FlatSpeed

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace TetrominoDeposition.Speed
open Ages Rays

/-- The premise consumed by strictNearZero_of_rays. The strict edge chord
plays no role here. -/
theorem affineRays_of.{v} (times : AffineTimes) (tails : AffineTails.{v})
    (stat : StationaryGradients.{v}) (lists : ListCount) (drift : NegativeDriftSum.{v})
    (a : AffinePaths.{v}) (b : AffineEnds.{v}) (c : AffineCombination.{v}) (d : AffineCost.{v}) :
    ∀ α : unitInterval, 0 < (α : ℝ) → Ages.AtFraction.{v} α (fun X => AffineRays X.speed) := by
  intro α _ Ω _ X _
  by_contra hfail
  obtain ⟨l,r,ν,p,hlr,he,hl,hr⟩ := finiteEndpoints X.speed (speed_cont X) hfail
  let u := (l+r)/2
  let h := min ((r-l)/2) X.d
  have hu : u ∈ Icc l r := by unfold u; constructor <;> linarith
  have w : Piece X l r u ν h := by
    have hm : h ≤ (r-l)/2 := min_le_left _ _
    refine ⟨lt_min (by linarith) X.d_pos,min_le_right _ _,?_,?_,?_⟩
    · unfold u; linarith
    · unfold u; linarith
    · intro e hev
      rw [he e hev,he u hu]
      ring
  have paths := a tails Ω X l r u ν h w
  have ends := b tails Ω X l r u ν h w paths
  have laws := stat.2.2.2.2.1 Ω X
  obtain ⟨μ₁,h₁⟩ := (laws l).1
  obtain ⟨μ₂,h₂⟩ := (laws r).1
  have L : Law X l μ₁ := ⟨h₁,(laws l).2 hl μ₁ h₁⟩
  have R : Law X r μ₂ := ⟨h₂,(laws r).2 hr μ₂ h₂⟩
  have e₁ := ends l (.inl rfl) μ₁ L
  have e₂ := ends r (.inr rfl) μ₂ R
  have sm := (c Ω X l r u ν h w paths).2 μ₁ μ₂ L R e₁ e₂
  obtain ⟨hc,hs⟩ := d tails Ω X l r u ν h w paths μ₁ μ₂ L R e₁ e₂ sm
  exact RaysFinish.excludes times lists (listBarrier_of lists drift) w.pos paths hc hs

end TetrominoDeposition.Speed
