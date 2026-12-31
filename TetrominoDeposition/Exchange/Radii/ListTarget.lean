/-
Le Chen. The patches at all radii of the list, on one space of randomness, and the
clauses `Locality` and `Shells` for them. Definitions and statement only. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Patch
public import TetrominoDeposition.Exchange.Radii.Guard
public import TetrominoDeposition.Exchange.Radii.Paths
public import TetrominoDeposition.Exchange.Radii.Setup
public import TetrominoDeposition.Exchange.RadiiTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Scales Readers LocalTests side assign)
open Cell (AxisZ Copies Horizon Tag)
open Graphical (Counts)
open Match (Adds Bounds Admitted Tested)

/-- The levels of the radii before the i-th in the list, at distance at least b. -/
def sooner (ρ : ℝ) (n b : ℕ) (i : Fin (Ordered.dyadicCount n ρ)) : Set ℕ :=
  {j | ∃ a : Fin (Ordered.dyadicCount n ρ), a.val + b ≤ i.val ∧ j = level ρ n a}

/-- The patch at the i-th radius. The inner shell tests and the conull set K are the shell event,
the outer shell tests the outer event, the strips of the larger radii the guard. The options event
is the set V at every radius. -/
def family {C : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C) (A : ℝ) (N : Clock → Counts)
    (B : Clock → Cell.Bits) (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs)
    (μ : Measure Clock) (swap : Horizon → Pairs → Pairs)
    (fill : Horizon → Pairs → Clock × Clock → Pairs) (wt : Ordered.Weights Pairs) (S : Scales)
    (v D h w L : ℝ) (U : Readers) (σ Z : ℝ) (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ))
    (ρ : ℝ) (n b : ℕ) {R : Type}
    (c : Fin (Ordered.dyadicCount n ρ) → Clock × Clock → R → Clock × Clock) (K V : Set Pairs)
    (ready : Fin (Ordered.dyadicCount n ρ) → Set Pairs) (i : Fin (Ordered.dyadicCount n ρ)) :
    Ordered.Patch Pairs (Clock × Clock) R (Option Signature) :=
  patch hC A N B l good G μ swap fill wt S (Variables.radius (level ρ n i)) D h w L (c i)
    (view C A ⁻¹' Variables.inside U σ Z D h (level ρ n i) ∩ K)
    (view C A ⁻¹' Variables.outside U σ Z D h (level ρ n i))
    (view C A ⁻¹' strips U σ Z D (level ρ n i) (sooner ρ n b i)) (ready i)
    {x | Admitted E Φ S v (Variables.radius (level ρ n i)) D h ((n : ℝ) ^ (6 : ℝ)) (view C A x)} V

/-- The clauses `Locality` and `Shells` over the list. The distance b comes after h, the constants
of the change and ε, and before D, Z and n. The set K is chosen inside any set of full measure.
The constant M+1 is that of `density_clause`, since both clauses share one constant. -/
def ListSupply : Prop :=
  ∀ (α : unitInterval) (μ : Measure Clock) [IsProbabilityMeasure μ] (N : Clock → Counts)
    (B : Clock → Cell.Bits), Reads α μ N B → Measurable (Cell.stored N B) →
  ∀ (C : ℝ → ℤ → AxisZ → AxisZ) (hC : Translates C),
    Measurable (fun x : ℝ × ℤ × AxisZ => C x.1 x.2.1 x.2.2) →
  ∀ (S : Scales) (v : ℝ → ℝ), S.Physical v →
  ∀ (U : Readers) (σ : ℝ), LocalTests S.B (shellLaw μ (Cell.stored N B)) U →
    Variables.Rare (shellLaw μ (Cell.stored N B)) U σ →
  ∀ (e : ℕ) (M q ε : ℝ), 2 ≤ e → 0 < M → 0 < q → 0 < ε →
  ∃ b : ℕ, 0 < b ∧ ∀ (D Z : ℝ) (good' : Set Copies), 1 ≤ D → 1 ≤ Z →
    (∀ᵐ x ∂(μ.prod μ).prod (μ.prod μ), Variables.sampled (Cell.stored N B) x ∈ good') →
  ∀ (ρ : ℝ) (n : ℕ), (∀ i : Fin (Ordered.dyadicCount n ρ), e + 1 ≤ level ρ n i) →
  ∀ (A : ℝ) (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs)
    (swap : Horizon → Pairs → Pairs) (fill : Horizon → Pairs → Clock × Clock → Pairs)
    (τ : Measure Cut) [IsProbabilityMeasure τ],
    Fine N B A good → Operations C A G swap fill → OperationLaws C A G swap fill μ τ →
  ∀ (wt : Ordered.Weights Pairs) (w L : ℝ) (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)),
    let h : ℝ := 1 / 2^e
    (∀ i : Fin (Ordered.dyadicCount n ρ), ∀ z ∈ good',
      z ∈ Variables.good U σ Z D (level ρ n i) →
        ∀ J : List ℕ, (∀ j ∈ J, j ≤ level ρ n i) → ∀ k,
          Tested E Φ S (v 0) (Variables.radius (level ρ n i)) h ((n : ℝ) ^ (6 : ℝ))
            (side k (assign S.B D J z))) →
  ∀ (R : Type) [MeasurableSpace R] (κ : Measure R) [IsProbabilityMeasure κ]
    (pts : Fin (Ordered.dyadicCount n ρ) → Clock × Clock → R → Bool → Set (ℝ × Tag))
    (c : Fin (Ordered.dyadicCount n ρ) → Clock × Clock → R → Clock × Clock),
    (∀ i, Adds S (Variables.radius (level ρ n i)) D (pts i) (c i)) →
    (∀ i, ((μ.prod μ).prod κ).map (uncurry (c i)) ≤ ENNReal.ofReal M • μ.prod μ) →
  ∀ η : ℝ,
    MeasurableSet (Variables.excess U σ Z D (1-ρ/2) (1-ρ/4) n (1/100)) →
    (shellLaw μ (Cell.stored N B)).real
      (Variables.excess U σ Z D (1-ρ/2) (1-ρ/4) n (1/100)) ≤ η →
  ∀ K₀ : Set Pairs, (∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ K₀) →
  ∃ K ⊆ K₀ ∩ G, MeasurableSet K ∧ (∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ K) ∧
    ∀ (ready : Fin (Ordered.dyadicCount n ρ) → Set Pairs)
      (T : Ordered.Tests Pairs (Ordered.dyadicCount n ρ)), MeasurableSet T.V →
      let p := family hC A N B l good G μ swap fill wt S (v 0) D h w L U σ Z E Φ ρ n b c K T.V ready
      (∀ i, T.shell i = (p i).Eᶜ) → (∀ i, T.guard i = ((p i).d.guardTest κ q)ᶜ) →
        Ordered.Locality (τ.prod τ) (μ.prod μ) (μ.prod μ) κ wt T p b q ∧
          Ordered.Shells (τ.prod τ) (μ.prod μ) T p b (M+1) q ε η

end TetrominoDeposition.Exchange.Radii
