/-
Le Chen. One fast return and two exclusions in a slab of the one-cell process. Book, Chapter
15 (L:power-return). Statement only.
-/
module

public import TetrominoDeposition.Cell.PowerRateTarget
public import TetrominoDeposition.Cell.PowerDisjointConsumerTarget
public import TetrominoDeposition.Ring.DyadicBox.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest

universe u

namespace Return

/-- A set of times for the real subinterval [σ, τ]: all of the open interval,
and either endpoint or not. -/
def Window (σ τ : Time) (w : Set Time) : Prop := Ioo σ τ ⊆ w ∧ w ⊆ Icc σ τ

/-- A path over the whole slab (s₀, s₀ + ℓ] from i back to i that stays within
W of i and earns q. The trace reads from the output i at the top time. -/
def Returns (n : Counts) (M : Bits) (s₀ ℓ : Time) (i : ℤ) (W : ℝ) (q : ℤ) : Prop :=
  ∃ V : Set ℤ, Ring.Box.segment n M s₀ (Ioc s₀ (s₀ + ℓ)) i i q V ∧
    V ⊆ {z | |(z:ℝ) - i| ≤ W}

/-- Some path on a subinterval [σ, τ] of the slab, from an output y within W of
i at time τ, free to leave, earns at least v (τ − σ) + g. Either endpoint may
carry a launch, and σ = τ is allowed. -/
def Exceeds (n : Counts) (M : Bits) (v : ℝ) (s₀ ℓ : Time) (i : ℤ) (W g : ℝ) : Prop :=
  ∃ (y : ℤ) (σ τ : Time) (w : Set Time) (x q : ℤ) (V : Set ℤ),
    |(y:ℝ) - i| ≤ W ∧ s₀ ≤ σ ∧ σ ≤ τ ∧ τ ≤ s₀ + ℓ ∧ Window σ τ w ∧
      Ring.Box.segment n M σ w y x q V ∧ v * ((τ:ℝ) - σ) + g ≤ q

/-- A path from the output y, read back to x, with the set S of the launches
it uses: the part strictly after σ, then the optional launch at σ, as in
`Ring.Box.segment`. -/
def Uses (n : Counts) (M : Bits) (σ : Time) (w : Set Time) (y x q : ℤ) (S : Finset Key) :
    Prop :=
  ∃ (z r p : ℤ) (cs₁ cs₂ : List ℤ) (S₁ S₂ : Finset Key),
    DisjCert.UsedKeys n (marks M) σ S₁ y (w ∩ Ioi σ) cs₁ z r ∧
    DisjCert.UsedKeys n (marks M) σ S₂ z (w ∩ {σ}) cs₂ x p ∧ q = r + p ∧ S = S₁ ∪ S₂

/-- Two such paths, each on its own subinterval and from its own output,
using disjoint sets of launches, each earning at least v times its duration
plus g. -/
def ExceedsTwice (n : Counts) (M : Bits) (v : ℝ) (s₀ ℓ : Time) (i : ℤ) (W g : ℝ) : Prop :=
  ∃ (y₁ y₂ : ℤ) (σ₁ τ₁ σ₂ τ₂ : Time) (w₁ w₂ : Set Time) (x₁ q₁ x₂ q₂ : ℤ)
    (S₁ S₂ : Finset Key), Disjoint S₁ S₂ ∧
    (|(y₁:ℝ) - i| ≤ W ∧ s₀ ≤ σ₁ ∧ σ₁ ≤ τ₁ ∧ τ₁ ≤ s₀ + ℓ ∧ Window σ₁ τ₁ w₁ ∧
      Uses n M σ₁ w₁ y₁ x₁ q₁ S₁ ∧ v * ((τ₁:ℝ) - σ₁) + g ≤ q₁) ∧
    (|(y₂:ℝ) - i| ≤ W ∧ s₀ ≤ σ₂ ∧ σ₂ ≤ τ₂ ∧ τ₂ ≤ s₀ + ℓ ∧ Window σ₂ τ₂ w₂ ∧
      Uses n M σ₂ w₂ y₂ x₂ q₂ S₂ ∧ v * ((τ₂:ℝ) - σ₂) + g ≤ q₂)

end Return

open Return Rate

/-- L:power-return for a rate I. The power D₃ and the constant C come first.
For each gain b ≤ 1/2 at which doubling costs at most eight times, there are a
width w and a unit of length l₀, both at most C b^(−D₃). For every multiple
ℓ = m l₀ that is at least C b^(−D₃), every slab start s₀ and every centre i:
(1) a test F₁ of the slab, chosen before the clock space, of probability at
least exp(−1.1 ℓ I(b)), on which a path returns from i to i within w and earns
at least (v + b) ℓ; (2) two paths on disjoint launches, each earning
v times its duration plus 0.995 b ℓ, have probability at most
exp(−1.75 ℓ I(b)); (3) so has one path earning v times its duration plus 3 b ℓ. -/
def PowerReturn (α : unitInterval) (I : ℝ → ℝ) : Prop :=
  ∃ D₃ C : ℝ, 0 < D₃ ∧ 1 ≤ C ∧
    ∀ b : ℝ, 0 < b → b ≤ 1/2 → I (2*b) ≤ 8 * I b →
    ∃ w l₀ : ℕ, 1 ≤ w ∧ 1 ≤ l₀ ∧ (w:ℝ) ≤ C * b^(-D₃) ∧ (l₀:ℝ) ≤ C * b^(-D₃) ∧
    ∀ m : ℕ, C * b^(-D₃) ≤ ((m * l₀ : ℕ) : ℝ) → ∀ (s₀ : Time) (i : ℤ),
      let ℓ : Time := ((m * l₀ : ℕ) : Time)
      ∃ F₁ : Set ClockField, IsLocal (box (s₀ + ℓ) ℓ i w) F₁ ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
          let v := velocity P N (marks ∘ B) 0
          Real.exp (-(1.1 * ℓ * I b)) ≤ P.real {ω | fieldOf (N ω) (B ω) ∈ F₁} ∧
          (∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∈ F₁ →
            ∃ q : ℤ, Returns (N ω) (B ω) s₀ ℓ i w q ∧ (v + b) * ℓ ≤ q) ∧
          P {ω | ExceedsTwice (N ω) (B ω) v s₀ ℓ i w (0.995 * b * ℓ)} ≤
            ENNReal.ofReal (Real.exp (-(1.75 * ℓ * I b))) ∧
          P {ω | Exceeds (N ω) (B ω) v s₀ ℓ i w (3 * b * ℓ)} ≤
            ENNReal.ofReal (Real.exp (-(1.75 * ℓ * I b)))

/-- The producer. Its inputs: the rate (F12b), the disjoint launches (F12c)
and its form for two given paths. -/
def ReturnFromRate : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PowerDisjoint.{u} → TwoRouteDisjointCert →
    ∀ I : ℝ → ℝ, RateBasics.{u} α I → PowerReturn.{u} α I

end TetrominoDeposition.Cell
