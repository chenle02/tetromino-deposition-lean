/- Le Chen. Combining the common rates with the chosen parameters. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Choice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

/-- What remains at fixed geometry. All constants in Chosen precede η.
The diameter and cap rates are available with the chosen exponents. -/
def AtGeometry : Prop :=
  ∀ (g : ℝ → ℝ) (M : Swap.Space) (B : Swap.Setting) (F : Design) (c₁ : ℝ),
    Inputs.{u} → Cuts.Speed.{u} g → B.S.Physical g →
    Swap.Rates.{u} B.S c₁ B.b₀ → Swap.Range B.S c₁ B.ρ B.ζ B.a →
    Refill.Positive.{u} B.S B.ρ B.ζ B.b₀ →
    M.Law → B.Geometry → B.ShellInput M → Chosen.{u} B F M (g 0) →
    B.MatchingInput M

theorem assembly_of (compute : AtGeometry.{u}) : Assembly.{u} := by
  intro inputs clocks one g S hg hS
  obtain ⟨M,hM⟩ := clocks
  obtain ⟨c₁,hc₁,hd⟩ := inputs.diameter g S hg hS
  obtain ⟨b,hb,hcap⟩ := cap inputs.mass hg hS
  obtain ⟨b',_,hpos⟩ := inputs.positive g S hg hS c₁ hc₁ (diameter hd)
  let b₀ := max b b'
  have hb₀ : 0 < b₀ := hb.trans_le (le_max_left _ _)
  have rates : Swap.Rates.{u} S c₁ b₀ := ⟨hc₁,hb₀,hd,hcap _ (le_max_left _ _)⟩
  refine ⟨c₁,b₀,rates,fun ρ ζ a hr => ?_⟩
  have hρ : ρ ∈ Ioo 0 (1/2) := ⟨hr.1.1,(lt_min_iff.mp hr.1.2).1⟩
  have pos := hpos b₀ (le_max_right _ _) ρ ζ hr.1.1 hr.1.2 hr.2.1.1 hr.2.1.2
  have mt := (inputs.refill g S hg hS ρ ζ b₀ hρ hr.2.1.1 hr.2.1.2 hb₀ pos).2.2
  have hm := one inputs.crossings g S hg hS M hM
  obtain ⟨B,F,setup,choice⟩ := select (a := a) hg hS hM hρ inputs.shells hm mt
  refine ⟨M,B,setup,?_⟩
  obtain ⟨rfl,hbB,rfl,rfl,rfl,_,geo,shell⟩ := setup
  rw [← hbB] at rates pos
  exact compute g M B F c₁ inputs hg hS rates hr pos hM geo shell choice

end TetrominoDeposition.Sh.SquareMatch.Build
