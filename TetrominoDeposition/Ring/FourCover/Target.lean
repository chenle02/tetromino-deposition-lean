/-
Le Chen. A shortfall and a displacement penalty on every cover interval of the duplicated
ring, the first part of L:rc-four. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Cell.AssociationTarget
public import TetrominoDeposition.Ring.ConditionalLow.Target
public import TetrominoDeposition.Ring.ConditionalLocal.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift

namespace FourCover

open scoped Classical in
/-- Counts in (s,t] at the lifts of J, reading the clock of rep L z at z.
On the field of n and m this is localData J s t (rep L) n m. -/
def ringData (L : ℕ) (J : Set ℤ) (s t : Time) (X : Cell.ClockField) :
    Cell.Observation → ℕ :=
  Cell.region (fun p => if p.1 ∈ J then Ioc s t else ∅) (fun p => X (rep L p.1, p.2))

/-- Every path that reads all the letters after the prefix through s and
up to time t, with any start and terminal lift, scores at most h. -/
def fullPaths {L : ℕ} (w : Time → List (Letter L)) (s t : Time) (h : ℝ) : Prop :=
  ∀ (x y q : ℤ) (V : Set ℤ), traceRing ((w t).drop (w s).length) x y q V → (q : ℝ) ≤ h

/-- Every path between two ordered cuts in (s,t] obeys the bound. A cut
can lie between the two copies of a duplicated launch. -/
def allCuts {L : ℕ} (w : Time → List (Letter L)) (s t : Time)
    (ok : Time → Time → ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ a₁ a₂ : Time, s ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ t →
    ∀ i j : ℕ, (w s).length ≤ i → i ≤ j → Returns.cut w a₁ i → Returns.cut w a₂ j →
      ∀ (x y q : ℤ) (V : Set ℤ), traceRing (((w a₂).take j).drop i) x y q V →
        ok a₁ a₂ x y q

end FourCover

open FourCover

/-- Properties 1 and 2 of L:rc-four, conditional on the line inputs of
L:rc-box and L:tt-shortfall. On C_{2L} with duplicated clocks, cover the
lift by intervals of radius ⌊D₀ B²⌋ around centres that are B²/4 apart
modulo L, with every site within B² of a centre modulo L. On each interval one decreasing local event has probability at
least q₀. Together the events give the full shortfall δB, with the δ of
the line input, and the penalty |x−y|/(4B) on every subinterval. The
constants do not depend on the window, the width L or the centres. -/
def FourCoverBound.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < p D) →
    ∃ M D₀ q₀ C₀ S : ℝ, 0 ≤ M ∧ 1 ≤ D₀ ∧ 0 < q₀ ∧ 1 ≤ C₀ ∧ t₀ ≤ S ∧ t₁ ≤ S ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (K : Ω → Cell.Bits), MarkedClocks α P N K →
        let v := Cell.velocity P N (Cell.marks ∘ K) 0
        Box.fullPenalty P N K v B t₀ A c → Box.lineShortfall P N K v B δ t₁ p →
        let X := fun ω => Cell.fieldOf (N ω) (K ω)
        ∀ s t : Time, s ≤ t → S ≤ (t : ℝ) - s →
          let b := B ((t : ℝ) - s)
          let r : ℤ := ⌊D₀ * b^2⌋
          ∀ (L : ℕ) [NeZero L], C₀ * b^2 ≤ (L : ℝ) →
            ∃ (cs : Finset ℤ) (G : ℤ → Set Cell.ClockField),
              (∀ z ∈ cs, InjOn (fun y : ℤ => (y : ZMod L)) (Icc (z - r) (z + r))) ∧
              (cs.card : ℝ) ≤ C₀ * L / b^2 ∧
              (∀ y : ℤ, ∃ z ∈ cs, ∃ k : ℤ, |((y - z - k*L : ℤ) : ℝ)| ≤ b^2) ∧
              (∀ z ∈ cs, ∀ z' ∈ cs, z ≠ z' → ∀ k : ℤ, b^2/4 ≤ |((z - z' - k*L : ℤ) : ℝ)|) ∧
              (∀ z ∈ cs, ∃ E : Set (Cell.Observation → ℕ), MeasurableSet E ∧
                G z = {Y | ringData L (Icc (z - r) (z + r)) s t Y ∈ E}) ∧
              (∀ z ∈ cs, MeasurableSet (G z)) ∧
              (∀ z ∈ cs, Cell.MonotoneByInsertion P α X false (G z)) ∧
              (∀ z ∈ cs, q₀ ≤ P.real {ω | X ω ∈ G z}) ∧
              (∀ (n : Counts) (m : Cell.Bits), regular n →
                (∀ z ∈ cs, Cell.fieldOf n m ∈ G z) →
                let w := fun T : Time => doubled (word L n m T)
                fullPaths w s t (v * ((t : ℝ) - s) - δ * b) ∧
                allCuts w s t (fun a₁ a₂ x y q => Box.bound v (1/(4*b)) (M*b) a₁ a₂ x y q)) ∧
              Real.exp (-(C₀ * L / b^2)) ≤ P.real {ω | ∀ z ∈ cs, X ω ∈ G z}

end TetrominoDeposition.Ring
