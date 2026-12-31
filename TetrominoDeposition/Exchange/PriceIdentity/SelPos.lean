/-
Le Chen. Rightmost selected geodesic positions from Cell.parentSelection
(stayFirst = false, right = true, zero profile at time 0).
Monotonicity in the output site and coalescence below a common cut position.
-/

module
public import TetrominoDeposition.Cell.ParentSelectionClosure
public import TetrominoDeposition.Exchange.PriceIdentity.WinExchange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

/-- Rightmost parent array at the one horizon `hor` with zero initial profile. -/
def rParents (n : Counts) (b : Bits) (hor : Time) : Parents :=
  bestParents n b 0 hor (fun _ => 0) false (fun _ => true)

/-- Site at cut time `r` of the rightmost selected path to output `y` at `hor`. -/
def selPos (n : Counts) (b : Bits) (hor r : Time) (y : ℤ) : ℤ :=
  (selected n (rParents n b hor) (Ioc r hor) y).2.1

lemma rParents_legal {n : Counts} {b : Bits} {hor : Time} (hn : good n) :
    Legal b (rParents n b hor) :=
  (Cell.parentSelection.2 n hn b 0 hor (fun _ => 0) false (fun _ => true)).1

lemma selPos_mono_y {n : Counts} {b : Bits} {hor r : Time} (hn : good n) {y₁ y₂ : ℤ}
    (hy : y₁ ≤ y₂) : selPos n b hor r y₁ ≤ selPos n b hor r y₂ := by
  have hBdd : BddAbove (Ioc r hor) := ⟨hor, fun t ht => ht.2⟩
  obtain ⟨hfol, hroute, hmono, hcmp, hcat⟩ :=
    Cell.parentSelection.1 n hn b (rParents n b hor) (rParents_legal hn) (Ioc r hor) hBdd
  exact hmono hy

lemma selPos_coalesce_below {n : Counts} {b : Bits} {hor r s : Time} (hn : good n)
    (hsr : s ≤ r) (hrh : r ≤ hor) {y₁ y₂ : ℤ}
    (h : selPos n b hor r y₁ = selPos n b hor r y₂) :
    selPos n b hor s y₁ = selPos n b hor s y₂ := by
  have hBdd : BddAbove (Ioc s hor) := ⟨hor, fun t ht => ht.2⟩
  obtain ⟨hfol, hroute, hmono, hcmp, hcat⟩ :=
    Cell.parentSelection.1 n hn b (rParents n b hor) (rParents_legal hn) (Ioc s hor) hBdd
  have hcatA := hcat (Ioc s r) (Ioc r hor) (Set.Ioc_union_Ioc_eq_Ioc hsr hrh).symm
    (fun u hu v hv => lt_of_le_of_lt hu.2 hv.1)
  dsimp only at hcatA
  have e₁ := (hcatA y₁).2.1
  have e₂ := (hcatA y₂).2.1
  have l₁ : (selected n (rParents n b hor) (Ioc r hor) y₁).2.1 =
      selPos n b hor r y₁ := rfl
  have l₂ : (selected n (rParents n b hor) (Ioc r hor) y₂).2.1 =
      selPos n b hor r y₂ := rfl
  rw [l₁] at e₁
  rw [l₂] at e₂
  change (selected n (rParents n b hor) (Ioc s hor) y₁).2.1 =
    (selected n (rParents n b hor) (Ioc s hor) y₂).2.1
  rw [e₁, e₂, h]

end TetrominoDeposition.Exchange.PriceIdentity
