/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Give the two-bin
estimate at any deterministic origin. Adapted from Shells.Tilted.UniformJoin.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofTest
public import TetrominoDeposition.Shells.Tilted.UniformJoin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

/-- The estimate of `LongJoin` with its constants displayed. -/
def LongJoinWith {Ω : Type*} [MeasurableSpace Ω] (D C c ν r₁ : ℝ) (P : Measure Ω)
    (f : Ω → AxisZ) (B : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ e r M z₁ z₂ : ℝ, r₁ ≤ r → 1 ≤ M → |z₁ - z₂| ≤ D * M * B r ^ 2 →
    P.real {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
      time a = e → time b = e + M * r →
      |(x:ℝ) - z₁| ≤ B r ^ 2 → |(y:ℝ) - z₂| ≤ B r ^ 2 →
      Slab.Reach (f w) v a b x y (C * M * B r)} ≤ C * Real.exp (-(c * M^ν))

/-- Place a prescribed slab entirely in the negative half-axis.
The margin of one avoids the origin on both ordinary faces. -/
theorem long_join (paths : UprightPaths.{u}) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hd : TwoBins.{u} (v 0) S) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C c ν r₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        LongJoinWith D C c ν r₁ (P.prod P)
          (Prod.map (Cell.stored N M) (Cell.stored N M)) S.B (v 0) := by
  obtain ⟨C,c,ν,r₁,hC,hc,hν,hr₁,h⟩ := hd D hD
  refine ⟨C,c,ν,r₁,hC,hc,hν,?_⟩
  intro Ω _ P _ N M hm e r K z₁ z₂ hr hK hz
  have ht := mul_pos (zero_lt_one.trans_le hK) (hS.t₀_pos.trans_le (hr₁.trans hr))
  refine (axis_world hm).use_slab paths (h 1 r K z₁ z₂ hr hK hz) (e+K*r+1) ?_
  intro n X _ hx ok a b x y ha hb h₁ h₂ hx' hy'
  obtain ⟨hs,hs₁,hs₂⟩ := Slab.shifted_panel ha hb h₁ h₂ ht
  exact hx.push (by linarith) (ok _ _ _ _ hs hs₁ hs₂ hx' hy')

end TetrominoDeposition.Sh.Upright.TiltedPanel
