/-
Le Chen. The line box estimate conditional on first ratios and the fixed penalty. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Cell.VelocityTarget
public import TetrominoDeposition.Ring.ConfinedLaw.Target
public import TetrominoDeposition.Ring.DyadicBox.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined

namespace Box

/-- The large-time part of the first ratios, with W written as B squared. -/
def firstRatios (B : ℝ → ℝ) (t₀ a R : ℝ) : Prop :=
  1 ≤ t₀ ∧ 0 < a ∧ 1 ≤ R ∧ (∀ t, t₀ ≤ t → 0 < B t) ∧ MonotoneOn B (Ici t₀) ∧
    ∀ s t, t₀ ≤ s → s ≤ t →
      (t/s)^a / R ≤ B t / B s ∧ B t / B s ≤ Real.sqrt (t/s)

/-- E:fixed-penalty restricted to the whole duration, starting at time zero.
The backward start x is the physical output. There is no restriction on y. -/
def fullPenalty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (M : Ω → Cell.Bits) (v : ℝ) (B : ℝ → ℝ) (t₀ A c : ℝ) : Prop :=
  ∀ l : Time, t₀ ≤ (l : ℝ) → ∀ z u : ℝ, 1 ≤ u →
    let b := B (l : ℝ)
    P.real {ω | ∃ (x y q : ℤ) (cs : List ℤ), |(x : ℝ) - z| ≤ b^2 ∧
      Route (N ω) (Cell.marks (M ω)) 0 x (Ioc 0 l) cs y q ∧
      ¬ bound v (1/(2*b)) (u*b) 0 l x y q} ≤ A * Real.exp (-(c*u))

/-- Simultaneously test every confined path, allowing either layer at
each endpoint within the outer physical window (s,t]. -/
def allSubintervals (J : Set ℤ) (s t : Time) (v d E : ℝ) (n : Counts) (m : Cell.Bits) : Prop :=
  ∀ (a b : Time), s ≤ a → a ≤ b → b ≤ t →
  ∀ w : Set Time, Ioo a b ⊆ w → w ⊆ Icc a b → w ⊆ Ioc s t →
  ∀ (x y q : ℤ) (V : Set ℤ), V ⊆ J → segment n m a w x y q V →
    bound v d E a b x y q

end Box

open Box

/-- L:rc-box from the first ratios and full-duration penalty. One measurable
test works for every regular clock record. The tail constant is uniform
in the window, spatial centre, radius and tail parameter. -/
def ConditionalBox.{u} : Prop :=
  (∀ (J : Set ℤ) (s t : Time), s ≤ t → ∀ v d E : ℝ, 0 ≤ v →
    ∃ H : Set (Cell.Observation → ℕ), MeasurableSet H ∧
      ∀ n m, regular n → (localData J s t id n m ∈ H ↔ allSubintervals J s t v d E n m)) ∧
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), firstRatios B t₀ a R → 0 < A → 0 < c →
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        fullPenalty P N M v B t₀ A c →
        ∀ s t : Time, s ≤ t → t₀ ≤ (t : ℝ) - s → ∀ z D u : ℝ, 1 ≤ D → 1 ≤ u →
          let b := B ((t : ℝ) - s)
          let J := {x : ℤ | |(x : ℝ) - z| ≤ D*b^2}
          let ok := allSubintervals J s t v (1/(2*b)) (K*b*(u + Real.log (2+D)))
          let F := {ω | ¬ ok (N ω) (M ω)}
          NullMeasurableSet F P ∧ P.real F ≤ K * Real.exp (-u)

end TetrominoDeposition.Ring
