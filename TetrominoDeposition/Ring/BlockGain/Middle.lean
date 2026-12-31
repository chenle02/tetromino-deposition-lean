/-
Le Chen. The gain on the middle interval for fixed prices, in the words of the restarted
record. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.BlockGain.Rest
public import TetrominoDeposition.Ring.SplitRest.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring.BlockGain

open Graphical Lift ArcGain TwoChances ExteriorModel

/-- The middle gain for prices in 4G's range: 4G's equality of means for
`pw false`, its gain c A of `pw true` over `pw false` (both taken as the
hypothesis `h4G`, the 4G conclusion at this t, r and these prices), and
4L at the restarted record. -/
theorem middle_gain.{u} (hR : SplitRest.{u}) {α : unitInterval} (hα : 0 < (α : ℝ))
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} (t r : Time)
    (hr : MarkedClocks α P (fun ω => shiftCounts t (N ω)) (fun ω => shiftBits t (N ω) (K ω)))
    {L : ℕ} [NeZero L] (hL : 6 ≤ L) (c : ℝ) (F G : Surface (2*L))
    (h4G :
      let Nt := fun ω => shiftCounts t (N ω)
      let Kt := fun ω => shiftBits t (N ω) (K ω)
      let D := fun ω => launches L r (Nt ω) (Kt ω)
      let pw := fun (e : Bool) (q : Ω × Ω) =>
        paired (D q.1) r (Nt q.2) (bitsOf e) (rowsFor (2*L) e (Kt q.2))
      (∀ e : Bool, Integrable (fun q => top F G (pw e q)) (P.prod P)) ∧
      ∫ q, top F G (pw false q) ∂(P.prod P) =
        ∫ ω, top F G (doubled (word L (Nt ω) (Kt ω) r)) ∂P ∧
      c * Real.sqrt (L : ℝ) ≤ (∫ q, top F G (pw true q) ∂(P.prod P)) -
        ∫ q, top F G (pw false q) ∂(P.prod P)) :
    c * Real.sqrt (L : ℝ) ≤
      (∫ ω, top F G (word (2*L) (shiftCounts t (N ω)) (shiftBits t (N ω) (K ω)) r) ∂P) -
        ∫ ω, top F G (doubled (word L (shiftCounts t (N ω)) (shiftBits t (N ω) (K ω)) r)) ∂P := by
  obtain ⟨-, heq, hgain⟩ := h4G
  have h4L := (hR α hα Ω P _ _ hr L hL r F G).2.2
  dsimp only at heq hgain h4L
  linarith

/-- No loss on the middle interval for any real prices. -/
theorem middle_nonneg.{u} (hS : SplitMean.{u}) {α : unitInterval}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} (t r : Time)
    (hr : MarkedClocks α P (fun ω => shiftCounts t (N ω)) (fun ω => shiftBits t (N ω) (K ω)))
    {L : ℕ} [NeZero L] (hL : 6 ≤ L) (F G : Surface (2*L)) :
    0 ≤ (∫ ω, top F G (word (2*L) (shiftCounts t (N ω)) (shiftBits t (N ω) (K ω)) r) ∂P) -
        ∫ ω, top F G (doubled (word L (shiftCounts t (N ω)) (shiftBits t (N ω) (K ω)) r)) ∂P := by
  have h := (dup_le_split hS hr hL r F G).2.2
  linarith

end TetrominoDeposition.Ring.BlockGain
