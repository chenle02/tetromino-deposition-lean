/-
Le Chen. Launch and shift of a labelled array, for any stay reward `σ` and move reward `ρ`.
Statements only. Book, Chapter 20: the comparison of a ring after the shift with the same
departure before the shift, in the proof of P:sh-bar-price, and the table E:sh-bar-price-I7a.
`F` is the array of scores, `lab` its labels (`some true` is the list, `some false` the
singleton, `none` a vacant site) and `H` the continuation. The shift moves the entries of the
list one site left. No tie is excluded, and `σ`, `ρ` are any real numbers. One-cell versions:
`E_pair_out_true`, `E_pair_out_false` (Exchange/PriceIdentity/ArrSum.lean), `K1_max_identity`,
`K2_max_identity` (Exchange/PriceIdentity/ArrPair.lean).
-/
module

public import TetrominoDeposition.Bar.PriceDefs
public import TetrominoDeposition.Exchange.PriceIdentity.KBot

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Bar

open Exchange.PriceSample (shiftArr)
open Exchange.PriceIdentity (gSup)

/-- A site without a label is vacant. -/
def Vacant (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) : Prop := ∀ x, lab x = none → F x = ⊥

/-- A launch of the list at `z`, with no singleton next to it: launch and shift commute, and the
launch site moves to `z - 1`. -/
def ShiftLaunchLeft : Prop :=
  ∀ (σ ρ : ℝ) (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (z : ℤ),
    Vacant F lab → lab z = some true → lab (z-1) ≠ some false → lab (z+1) ≠ some false →
      launchArr σ ρ (z-1) (shiftArr F lab) =
        shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab)

/-- A launch of the singleton at `z`, with no list entry next to it: launch and shift commute,
and the launch site stays. -/
def ShiftLaunchRight : Prop :=
  ∀ (σ ρ : ℝ) (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (z : ℤ),
    lab z = some false → lab (z-1) ≠ some true → lab (z+1) ≠ some true →
      launchArr σ ρ z (shiftArr F lab) =
        shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab)

/-- First row of the table, the launch at `z` with the list at `z` and the singleton at `z + 1`.
Shifting first gives the better of `G_z` and `q + H(c)`, with `q = min(u + ρ, w)` and
`c = z + 1{u + ρ > w}`. -/
def TotalLeft : Prop :=
  ∀ (σ ρ : ℝ) (F H : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (z : ℤ) (u w : ℝ),
    Vacant F lab → lab z = some true → lab (z+1) = some false → lab (z-1) ≠ some false →
    F z = u → F (z+1) = w →
    BddAbove (range fun x => shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab) x + H x) →
      gSup (launchArr σ ρ (z-1) (shiftArr F lab)) H =
        max (gSup (shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab)) H)
          (((min (u+ρ) w : ℝ) : WithBot ℝ) + H (if u + ρ > w then z+1 else z))

/-- Second row of the table, the launch at `z + 1`: `q = min(u, w + ρ)` and
`c = z - 1{w + ρ > u}`. -/
def TotalRight : Prop :=
  ∀ (σ ρ : ℝ) (F H : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (z : ℤ) (u w : ℝ),
    lab z = some true → lab (z+1) = some false → lab (z+2) ≠ some true →
    F z = u → F (z+1) = w →
    BddAbove (range fun x =>
      shiftArr (launchArr σ ρ (z+1) F) (launchLab ρ (z+1) F lab) x + H x) →
      gSup (launchArr σ ρ (z+1) (shiftArr F lab)) H =
        max (gSup (shiftArr (launchArr σ ρ (z+1) F) (launchLab ρ (z+1) F lab)) H)
          (((min u (w+ρ) : ℝ) : WithBot ℝ) + H (if w + ρ > u then z-1 else z))

end TetrominoDeposition.Bar
