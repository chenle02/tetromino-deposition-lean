/-
Le Chen. A simultaneous low window and a local decreasing test. Book L:rc-early, L:rc-late and
L:rc-apart, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Target
public import TetrominoDeposition.Ring.ConditionalReturn.Concatenate
public import TetrominoDeposition.Cell.AssociationTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Lift Confined

/-- Every output lift in a band sees a flat height at most e.
The unrestricted search is allowed to wind around the ring. -/
def Intervals.lowBand {L : ℕ} [NeZero L] (w : List (Letter L))
    (z : ℤ) (d e : ℝ) : Prop :=
  ∀ x : ℤ, |(x:ℝ) - z| ≤ d → run w 0 (x : ZMod L) ≤ e

open scoped Classical in
/-- A reader of the clocks in the projected interval and (s,t].
On regular records it tests every path from the centre confined to J.
Insertion is tested on the actual marked field. -/
def Intervals.localLow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : unitInterval) (N : Ω → Counts) (M : Ω → Cell.Bits)
    (L : ℕ) [NeZero L] (s t : Time) (z : ℤ) (J : Set ℤ) (e η : ℝ) : Prop :=
  let X := fun ω => Cell.fieldOf (N ω) (M ω)
  let A := fun p : Cell.Tag => if p.1 ∈ rep L '' J then Ioc s t else ∅
  ∃ E : Set (Cell.Observation → ℕ), MeasurableSet E ∧
    let F := Cell.region A ⁻¹' E
    MeasurableSet F ∧ Cell.MonotoneByInsertion P α X false F ∧
    (∀ n m, regular n → (Cell.fieldOf n m ∈ F ↔
      ∀ (y q : ℤ) (V : Set ℤ), V ⊆ J →
        traceRing (Returns.sliceWord L n m s t) z y q V → (q:ℝ) ≤ e)) ∧
    η ≤ P.real (X ⁻¹' F)

/-- Conditional on the inputs of ConditionalLow. Use a common cutoff
and probability at all starting cuts, widths and spatial centres. -/
def ShiftLow.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < p D) →
    ∀ D K : ℝ, 1 ≤ D → 1 ≤ K →
    ∃ S η : ℝ, t₀ ≤ S ∧ 0 < η ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ A c → Box.lineShortfall P N M v B δ t₁ p →
        ∀ (L : ℕ) [NeZero L], 6 ≤ L → ∀ s t : Time, s ≤ t → S ≤ (t:ℝ) - s →
          ∀ z : ℤ,
            let b := B ((t:ℝ) - s)
            let h := v * ((t:ℝ) - s) - K*b
            let G := {ω | Intervals.lowBand (Returns.sliceWord L (N ω) (M ω) s t) z (D*b^2) h}
            MeasurableSet G ∧ η ≤ P.real G ∧
            ∀ d e : ℝ, 0 ≤ d → h ≤ e →
              let J := {x : ℤ | |(x:ℝ) - z| ≤ d}
              InjOn (fun x : ℤ => (x : ZMod L)) J →
              Intervals.localLow P α N M L s t z J e η

end TetrominoDeposition.Ring
