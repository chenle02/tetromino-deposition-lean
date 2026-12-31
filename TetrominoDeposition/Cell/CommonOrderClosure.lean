/-
Le Chen. The variance, direction and shortfall bounds, and after the strict drop the
scales and the joins, on the data of B14a. An assembly of commonBounds (B14a), fixedVariance,
conditionalDirections, shortfallSupply, conditionalShortfall, physicalScaleDrop (B13) and
Ring.joins. Only the last two use the strict drop.
-/
module

public import TetrominoDeposition.Cell.CommonOrderTarget
public import TetrominoDeposition.Cell.CommonBoundsClosure
public import TetrominoDeposition.Cell.FixedVarianceClosure
public import TetrominoDeposition.Cell.DirectionClosure
public import TetrominoDeposition.Cell.ShortfallSupplyClosure
public import TetrominoDeposition.Cell.ShortfallClosure
public import TetrominoDeposition.Cell.PhysicalScaleDropClosure
public import TetrominoDeposition.Ring.Join.Long

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables Ring.Join

universe u

/-- The ratios that the joins use, from the physical scales. -/
theorem ratios_of_physical {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) :
    Ratios S.B S.t₀ S.a S.b S.R :=
  ⟨h.t₀_ge, h.a_pos, h.ab, h.b_lt, h.R_ge,
    fun t ht => h.pos t (one_pos.trans_le (h.t₀_ge.trans ht)),
    h.mono.mono fun _ ht => one_pos.trans_le (h.t₀_ge.trans ht), h.ratios⟩

theorem commonOrder : CommonOrder.{u} := by
  intro α hα hm hc ha hl v B hv hB σ hσ
  obtain ⟨-, hF, hP, hS, -⟩ := commonBounds α hα hm hc ha hl v B hv hB σ hσ
  obtain ⟨-, -, -, hlim, hinv, -⟩ := id hB
  have hdir : Directions.{u} α (v 0) B :=
    conditionalDirections α hα ⟨B, 0, 0, 0, 0⟩ v hinv hlim
      (physicalPathTest_of_allowance ha) hF.1
  refine ⟨⟨?_, hdir, ?_⟩, fun hd => ?_⟩
  · obtain ⟨c, C, t₀, h1, h2, h3, H⟩ := fixedVariance α v B hα hlim hF.1 hP
    refine ⟨c, C, t₀, h1, h2, h3, ?_⟩
    intro Ω _ P _ N M hN
    have := H Ω P N M hN
    rw [hv Ω P N M hN] at this
    exact this
  · obtain ⟨δ, t₁, p, h1, h2, h3, H⟩ :=
      conditionalShortfall α hα B (shortfallSupply α v B hα hlim hF.1 hP hm)
    refine ⟨δ, t₁, p, h1, h2, h3, ?_⟩
    intro Ω _ P _ N M hN
    have := H Ω P N M hN
    rwa [hv Ω P N M hN] at this
  · obtain ⟨S, rfl, hS'⟩ := physicalScaleDrop α hα v B hB hF hS hd
    refine ⟨⟨S, rfl, hS'⟩, ?_⟩
    intro Ω _ P _ N M hN
    have := Ring.joins α hα S.B S.t₀ S.a S.b S.R (ratios_of_physical hS') Ω P N M hN
    rw [hv Ω P N M hN] at this
    exact this hdir

end TetrominoDeposition.Cell
