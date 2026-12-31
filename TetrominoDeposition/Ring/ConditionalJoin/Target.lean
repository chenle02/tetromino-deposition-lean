/-
Le Chen. Confined connections on the line, ring and duplicated ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift

/-- The fixed times 0 and l of L:tt-join. Both endpoints lie in the inner
interval. All ordered pairs must connect on the same clock record. -/
def Box.fullJoin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (M : Ω → Cell.Bits) (v : ℝ) (B : ℝ → ℝ) (D C p : ℝ) : Prop :=
  ∀ (l : Time) (z u : ℝ), 1 ≤ u → C*u^p ≤ (l:ℝ) →
    let b := B (l:ℝ)
    let I := {x : ℤ | |(x:ℝ) - z| ≤ D*b^2}
    let h := v * (l:ℝ) - C*b*u^p
    P.real {ω | ¬ joins I univ h (traceLine (N ω) (M ω) 0 (Ioc 0 l))} ≤ C * Real.exp (-u)

/-- L:rc-join from the two inputs of L:rc-box and the unconfined line
connections. The outer interval must project injectively modulo L
even when using the duplicated clocks at width 2L. -/
def ConditionalJoin.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ D C p : ℝ, 1 ≤ D → 0 < C → 0 < p →
    ∃ K q : ℝ, D ≤ K ∧ 1 ≤ q ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ A c → Box.fullJoin P N M v B D C p →
        ∀ (s t : Time), s ≤ t → ∀ z u : ℝ, 1 ≤ u → K*u^q ≤ (t:ℝ) - s →
          let T := (t:ℝ) - s
          let b := B T
          let I := {x : ℤ | |(x:ℝ) - z| ≤ D*b^2}
          let J := {x : ℤ | |(x:ℝ) - z| ≤ K*b^2*u^q}
          let h := v*T - K*b*u^q
          let F := {ω | joins I J h (traceLine (N ω) (M ω) s (Ioc s t))}
          NullMeasurableSet F P ∧ P.real Fᶜ ≤ K * Real.exp (-u) ∧
            ∀ (L : ℕ) [NeZero L], 3 ≤ L → InjOn (fun x : ℤ => (x : ZMod L)) J →
              let w := fun ω => (word L (N ω) (M ω) t).drop (total (sites L (N ω)) s)
              let G := {ω | joins I J h (traceRing (w ω))}
              let H := {ω | joins I J h (traceRing (doubled (w ω)))}
              MeasurableSet G ∧ MeasurableSet H ∧ P G = P F ∧ P H = P F ∧ G =ᵐ[P] H

end TetrominoDeposition.Ring
