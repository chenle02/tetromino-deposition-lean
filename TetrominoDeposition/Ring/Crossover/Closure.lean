/-
Le Chen. Conditional assembly of T:rc-powers at the type. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalCrossover.Closure
public import TetrominoDeposition.Ring.Crossover.Line
public import TetrominoDeposition.Ring.Crossover.Tables

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Graphical Shells.Variables Crossover

/-- 8D with 4J, 6A, the 6G implication and the outstanding line results
explicit. The physical scale, speed and variance comparison are joint
choices at each positive fraction. -/
theorem crossover_of.{u}
    (blocks : BlockGain.{u})
    (range : CountRange.{u})
    (fixedFromRange : CountRange.{u} → FixedTable.{u})
    (scale : ∀ α : unitInterval, 0 < (α : ℝ) → Scales)
    (speed : ∀ α : unitInterval, 0 < (α : ℝ) → ℝ → ℝ)
    (physical : ∀ α ha, (scale α ha).Physical (speed α ha))
    (boundsOnLine : ∀ α ha, Cell.DirectionBounds.{u} α (speed α ha) (scale α ha).B)
    (twoProfiles : ∀ α ha, Cell.TwoProfileBounds.{u} α (scale α ha).B)
    (pathTest : ∀ α : unitInterval, 0 < (α : ℝ) → Cell.PhysicalPathTest.{u} α)
    (increments : ∀ α : unitInterval, 0 < (α : ℝ) → Cell.FlatSpatialMoments.{u} α)
    (ttOrder : ∀ α : unitInterval, 0 < (α : ℝ) → FlatOrder.{u} α) :
    Crossover.{u} := by
  intro α ha
  have data : ∃ (S : Scales) (v : ℝ → ℝ), S.Physical v ∧
      Cell.DirectionBounds.{u} α v S.B ∧ Cell.TwoProfileBounds.{u} α S.B :=
    ⟨scale α ha, speed α ha, physical α ha, boundsOnLine α ha, twoProfiles α ha⟩
  obtain ⟨S, v, phys, tails, profiles⟩ := data
  obtain ⟨Ω, m, P, hp, N, M, hm⟩ := (Cell.flatConstruction.{u}.2.2 α).1
  have line := line_input ha phys tails profiles (ttOrder α ha) hm
  refine conditionalCrossover.{u} α ha S.B ?_ line
  have dirs := Cell.physicalDirections.{u} α ha S v phys (pathTest α ha) tails
  have moments := Cell.shortfallSupply.{u} α v S.B ha (Cell.Direction.grows phys)
    tails profiles (increments α ha)
  obtain ⟨δ, t₁, q, hδ, _, hq, low⟩ := Cell.conditionalShortfall.{u} α ha S.B moments
  obtain ⟨s, F, c, hF, hc, use⟩ := tails
  obtain ⟨hv, pen, _⟩ := use Ω P N M hm
  subst v
  let t₀ := max S.t₀ s
  obtain ⟨rat, first⟩ := ratios phys (show S.t₀ ≤ t₀ from le_max_left _ _)
  have upper := fun x y hx hy => (phys.ratios x y
    ((show S.t₀ ≤ t₀ from le_max_left _ _).trans hx) hy).2.1
  have join := (joins.{u} α ha S.B t₀ S.a S.b S.R rat Ω P N M hm dirs).2.1
  obtain ⟨C₁, p₁, h₁, hp₁, j₁⟩ := join 1 le_rfl
  obtain ⟨C₃, p₃, h₃, hp₃, j₃⟩ := join 3 (by norm_num)
  have full := penaltyBridge.{u} Ω P N M _ S.B s F c pen
  refine scale_tables blocks (fixedFromRange range) ha first phys.ab phys.b_lt upper
    hF hc hδ hq h₁ hp₁ h₃ hp₃ hm line ?_ (low Ω P N M hm) j₁ j₃ ?_
  · exact fun t ht => full t ((le_max_right _ _).trans ht)
  · exact fun t ht => phys.inverse t (zero_lt_one.trans_le (first.1.trans ht))

end TetrominoDeposition.Ring
