/-
Le Chen. Returns at a specified site on every subinterval. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift

namespace Returns

/-- Read either face at each endpoint, using only launches in (s,t].
The singleton requires a return to the very same integer lift. -/
def line (s t : Time) (x : ℤ) (J : Set ℤ) (v E : ℝ) (n : Counts) (m : Cell.Bits) : Prop :=
  ∀ a b : Time, s ≤ a → a ≤ b → b ≤ t →
    ∀ w : Set Time, Ioo a b ⊆ w → w ⊆ Icc a b → w ⊆ Ioc s t →
      joins {x} J (v * ((b : ℝ) - a) - E) (Box.segment n m a w)

/-- A cut at a has passed every earlier letter and no later letter.
The count can also lie between the two copies of a duplicated launch. -/
def cut {L : ℕ} (w : Time → List (Letter L)) (a : Time) (i : ℕ) : Prop :=
  i ≤ (w a).length ∧ ∀ r < a, (w r).length ≤ i

/-- The chronological letters between two ordered cuts, including
zero-duration choices, with no letter from the prefix through s. -/
def onWord {L : ℕ} (s t : Time) (x : ℤ) (J : Set ℤ) (v E : ℝ)
    (w : Time → List (Letter L)) : Prop :=
  ∀ a b : Time, s ≤ a → a ≤ b → b ≤ t →
    ∀ i j : ℕ, (w s).length ≤ i → i ≤ j → cut w a i → cut w b j →
      joins {x} J (v * ((b : ℝ) - a) - E) (traceRing (((w b).take j).drop i))

end Returns

/-- L:rc-local conditional on the line inputs of L:rc-join at D = 1.
One local event tests all subintervals at a specified site. Under
injectivity modulo L it reads both ring words with the same law. -/
def ConditionalLocal.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ C p ε : ℝ, 0 < C → 0 < p → 0 < ε →
    ∃ K S : ℝ, 1 ≤ K ∧ t₀ ≤ S ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ A c → Box.fullJoin P N M v B 1 C p →
        ∀ s t : Time, s ≤ t → S ≤ (t : ℝ) - s → ∀ x : ℤ,
          let b := B ((t : ℝ) - s)
          let J := {y : ℤ | |(y : ℝ) - x| ≤ b^2}
          let X := fun ω => localData J s t id (N ω) (M ω)
          ∃ H : Set (Cell.Observation → ℕ), MeasurableSet H ∧
            (∀ n m, regular n → (localData J s t id n m ∈ H ↔
              Returns.line s t x J v (K*b) n m)) ∧
            Measurable X ∧ P.real (X ⁻¹' Hᶜ) ≤ ε ∧
            ∀ (L : ℕ) [NeZero L], 3 ≤ L → InjOn (fun y : ℤ => (y : ZMod L)) J →
              let Y := fun ω => localData J s t (rep L) (N ω) (M ω)
              (∀ n m, regular n →
                let w := word L n m
                let ok := localData J s t (rep L) n m ∈ H
                (ok ↔ Returns.onWord s t x J v (K*b) w) ∧
                (ok ↔ Returns.onWord s t x J v (K*b) (doubled ∘ w))) ∧
              Measurable Y ∧ P.real (Y ⁻¹' Hᶜ) = P.real (X ⁻¹' Hᶜ)

end TetrominoDeposition.Ring
