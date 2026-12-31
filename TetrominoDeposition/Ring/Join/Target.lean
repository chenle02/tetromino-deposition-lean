/-
Le Chen. Connections at one scale and a longer connection, conditional on two choices of
direction. Book, Chapter 16, with L:tt-directions and E:tt-R.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Target
public import TetrominoDeposition.Cell.SplitCopies
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring

open Graphical

namespace Join

/-- The projection of `Scales.Physical`: positivity, monotonicity and both
power ratios with 0 < a < b < 1/2 (E:tt-R), and the square-root ratio. -/
def Ratios (B : ℝ → ℝ) (t₀ a b R : ℝ) : Prop :=
  1 ≤ t₀ ∧ 0 < a ∧ a < b ∧ b < 1/2 ∧ 1 ≤ R ∧ (∀ t, t₀ ≤ t → 0 < B t) ∧
    MonotoneOn B (Ici t₀) ∧ ∀ s t, t₀ ≤ s → s ≤ t →
      (t/s)^a / R ≤ B t / B s ∧ B t / B s ≤ R * (t/s)^b ∧ B t / B s ≤ Real.sqrt (t/s)

/-- L:tt-directions. For each sign a path of duration t from the output 0 at
time t to the input Z at time 0, chosen from the record (counts and marks) of (0,t] and one
uniform variable shared by both signs. The realized reward Q is a weight of
a route, almost surely. The choice at the output i is F applied to the record
shifted by i (input i + Z); its properties follow from `Cell.shifted_inputs`,
so no invariance clause is imposed. -/
def Directions.{w} (α : unitInterval) (v : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ c C t₁ : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : Time, t₁ ≤ (t : ℝ) →
    ∃ F : Bool → Cell.Catalogue × ℝ → ℤ × ℤ,
      (∀ τ, Measurable (F τ)) ∧
      (∀ τ x x' θ, Cell.atCut t x = Cell.atCut t x' → F τ (x, θ) = F τ (x', θ)) ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits) (U : Ω → ℝ),
        MarkedClocks α P N M → HasLaw U (volume.restrict (Icc (0:ℝ) 1)) P →
        IndepFun (fun ω => (N ω, M ω)) U P →
        let Z := fun τ ω => (F τ ((N ω, Cell.marks (M ω)), U ω)).1
        let Q := fun τ ω => (F τ ((N ω, Cell.marks (M ω)), U ω)).2
        (∀ᵐ ω ∂P, ∀ τ, Q τ ω ∈ Cell.weightsAt (N ω) (Cell.marks (M ω)) 0 t (Z τ ω) 0) ∧
        ∀ τ : Bool, Integrable (fun ω => (Z τ ω : ℝ)) P ∧
          c * B t ^ 2 ≤ (if τ then 1 else -1) * ∫ ω, (Z τ ω : ℝ) ∂P ∧
          let E := fun ω => Real.exp (c * (|(Z τ ω : ℝ)| / B t ^ 2 +
            max 0 ((t : ℝ) * v - Q τ ω) / B t))
          Integrable E P ∧ ∫ ω, E ω ∂P ≤ C

/-- A connection over [a,b] from the output x at time b to the input y at
time a, either layer at each end (Ioo a b ⊆ w ⊆ Icc a b), at cost at most K. -/
def Joined (n : Counts) (m : Cell.Bits) (v : ℝ) (a b : Time) (x y : ℤ) (K : ℝ) : Prop :=
  ∀ w : Set Time, Ioo a b ⊆ w → w ⊆ Icc a b →
    ∃ q V, Box.segment n m a w x y q V ∧ v * ((b : ℝ) - a) - q ≤ K

end Join

open Join

/-- L:tt-join and L:tt-long-join from L:tt-directions and E:tt-R, with the fixed-time corollary
`Box.fullJoin` used on the ring (ring-chapter). -/
def Joins.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (B : ℝ → ℝ) (t₀ a b R : ℝ), Ratios B t₀ a b R →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Directions.{u} α v B →
        -- L:tt-join
        (∀ D : ℝ, 1 ≤ D → ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
          ∀ (z u : ℝ) (t : Time), 1 ≤ u → C * u^k ≤ (t : ℝ) →
            P.real {ω | ¬ ∀ (s r : Time) (x y : ℤ), (r : ℝ) ≤ D * t →
              (t : ℝ) / 2 ≤ (r : ℝ) - s → (r : ℝ) - s ≤ 2 * t →
              |(x : ℝ) - z| ≤ D * B t ^ 2 → |(y : ℝ) - z| ≤ D * B t ^ 2 →
              Joined (N ω) (M ω) v s r x y (C * B t * u^k)} ≤ C * Real.exp (-u)) ∧
        -- the corollary at the times 0 and l, window (0,l]
        (∀ D : ℝ, 1 ≤ D → ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ Box.fullJoin P N M v B D C p) ∧
        -- L:tt-long-join
        (∀ D : ℝ, 1 ≤ D → ∃ C c ν r₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧
          ∀ (r M' : ℝ) (s : Time) (z₁ z₂ : ℝ), r₁ ≤ r → 1 ≤ M' →
            |z₁ - z₂| ≤ D * M' * B r ^ 2 →
            P.real {ω | ¬ ∀ (e : Time) (x y : ℤ), (e : ℝ) = s + M' * r →
              |(x : ℝ) - z₂| ≤ B r ^ 2 → |(y : ℝ) - z₁| ≤ B r ^ 2 →
              Joined (N ω) (M ω) v s e x y (C * M' * B r)} ≤ C * Real.exp (-(c * M'^ν)))

end TetrominoDeposition.Ring
