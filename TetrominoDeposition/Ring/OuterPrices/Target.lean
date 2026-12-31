/-
Le Chen. The prices from the two outer intervals of a duplicated block. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Lift

namespace OuterPrices

variable {M : ℕ} [NeZero M]

/-- The best score at each output y of w, from the prices g on its inputs.
The diagonal is finite by staying, so the junk value 0 never occurs. -/
def enter (w : List (Letter M)) (g : Surface M) : Surface M := fun y =>
  (Finset.univ.sup fun z => (g z : WithBot ℝ) + (passage w z y).map (fun k : ℤ => (k:ℝ))).unbotD 0

/-- The best score at each input x of w, to the prices f on its outputs. -/
def leave (w : List (Letter M)) (f : Surface M) : Surface M := fun x =>
  (Finset.univ.sup fun z => (passage w x z).map (fun k : ℤ => (k:ℝ)) + (f z : WithBot ℝ)).unbotD 0

/-- Subtract the maximum. -/
def normalize (h : Surface M) : Surface M := fun x => h x - peak h

end OuterPrices

open OuterPrices

/-- The outer-price step of P:rc-speed on C_{2L} with duplicated clocks,
under the inputs of L:rc-array. The block is (s₀,s₃]; its outer intervals
(s₀,s₁] and (s₂,s₃] have duration T with B(T)² = L, so A = √L. Given ε, one
event G of probability at least 1 − ε carries, for all end prices f and g at
once, normalized inner prices in [−KA,0]. The two outer words are
independent of the middle word on (s₁,s₂]. K precedes the width, T, the
times and every clock realization. -/
def OuterPrices.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a b R F c : ℝ), Box.firstRatios B t₀ a R →
      a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
      0 < F → 0 < c → ∀ C p : ℝ, 0 < C → 0 < p →
      ∀ ε : ℝ, 0 < ε → ∃ (L₀ : ℕ) (K : ℝ), 6 ≤ L₀ ∧ 0 < K ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
          let v := Cell.velocity P N (Cell.marks ∘ M) 0
          Box.fullPenalty P N M v B t₀ F c → Box.fullJoin P N M v B 3 C p →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
          ∀ s₀ s₁ s₂ s₃ : Time, s₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ s₃ →
            (s₁:ℝ) - s₀ = T → (s₃:ℝ) - s₂ = T →
            let piece := fun (s t : Time) (ω : Ω) =>
              doubled ((word L (N ω) (M ω) t).drop (total (sites L (N ω)) s))
            let A := Real.sqrt (L:ℝ)
            let G := {ω | ∀ (f g : Surface (2*L)) (x : ZMod (2*L)),
              -(K * A) ≤ normalize (enter (piece s₀ s₁ ω) g) x ∧
              normalize (enter (piece s₀ s₁ ω) g) x ≤ 0 ∧
              -(K * A) ≤ normalize (leave (piece s₂ s₃ ω) f) x ∧
              normalize (leave (piece s₂ s₃ ω) f) x ≤ 0}
            MeasurableSet G ∧ 1 - ε ≤ P.real G ∧
            ∀ (S : Set (List (Letter (2*L)) × List (Letter (2*L))))
              (S' : Set (List (Letter (2*L)))),
              P ({ω | (piece s₀ s₁ ω, piece s₂ s₃ ω) ∈ S} ∩ {ω | piece s₁ s₂ ω ∈ S'}) =
                P {ω | (piece s₀ s₁ ω, piece s₂ s₃ ω) ∈ S} * P {ω | piece s₁ s₂ ω ∈ S'}

end TetrominoDeposition.Ring
