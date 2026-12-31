/-
Le Chen. Slabs whose clocks can be changed on a nearly best continuation. Book, Chapter 15
(L:fixed-slab).
-/
module

public import TetrominoDeposition.Cell.BoxRedraw
public import TetrominoDeposition.Cell.PowerConnectionTarget
public import TetrominoDeposition.Cell.PowerReturnTarget
public import TetrominoDeposition.Cell.RedrawTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply

universe u

namespace Slab

/-- No launch exactly at the time s. -/
def Quiet (n : Counts) (s : Time) : Prop := ∀ z, ∀ᶠ u in 𝓝[<] s, n z u = n z s

/-- The time after j slabs of length ℓ, going down from s. Slab j is
(level s ℓ (j+1), level s ℓ j]. -/
def level (s : Time) (ℓ j : ℕ) : Time := s - ((j * ℓ : ℕ) : Time)

/-- A continuation from the site i at time s, down through k slabs. It is at x j
after j slabs and earns q j in slab j. Its total score is within g of the best
score from i. -/
def Chain (n : Counts) (B : Bits) (s : Time) (ℓ k : ℕ) (g : ℝ) (i : ℤ) (x q : ℕ → ℤ) : Prop :=
  x 0 = i ∧
  (∀ j < k, passage n (marks B) (level s ℓ (j+1)) (level s ℓ j) (x (j+1)) (x j) =
    (q j : WithBot ℤ)) ∧
  rest n (marks B) s i - g ≤
    ∑ j ∈ Finset.range k, (q j : ℝ) + rest n (marks B) (level s ℓ k) (x k)

/-- E:fixed-space, E:fixed-time and the depth bound in both directions, on the
times [s − R, s] and the sites within ρ of i. A list cs has one entry for each
launch of the path. -/
def Smooth (n : Counts) (B : Bits) (s R : Time) (i : ℤ) (ρ h C : ℝ) : Prop :=
  (∀ τ : Time, s - R ≤ τ → τ ≤ s → ∀ y z : ℤ, |(y:ℝ) - i| ≤ ρ → |(z:ℝ) - i| ≤ ρ →
    |rest n (marks B) τ y - rest n (marks B) τ z| ≤ |(y:ℝ) - z| + h) ∧
  ∀ σ τ : Time, s - R ≤ σ → σ ≤ τ → τ ≤ s →
    (∀ y : ℤ, |(y:ℝ) - i| ≤ ρ → rest n (marks B) σ y ≤ rest n (marks B) τ y ∧
      rest n (marks B) τ y - rest n (marks B) σ y ≤ C * ((τ:ℝ) - σ + h)) ∧
    ∀ (x y q : ℤ) (cs : List ℤ), |(x:ℝ) - i| ≤ ρ ∨ |(y:ℝ) - i| ≤ ρ →
      Route n (marks B) σ y (Ioc σ τ) cs x q → (cs.length : ℝ) ≤ C * ((τ:ℝ) - σ + h)

/-- On the fields of W there is a return to x earning (v+b)ℓ within w, no path
from within w earns 3bℓ above speed, and no two paths on disjoint launches each
earn 0.995bℓ above speed. -/
def Wins (W : Set ClockField) (v : ℝ) (s₀ ℓ : Time) (x : ℤ) (w b : ℝ) : Prop :=
  ∀ (n : Counts) (B : Bits), good n → Quiet n s₀ → fieldOf n B ∈ W →
    (∃ q : ℤ, Return.Returns n B s₀ ℓ x w q ∧ (v + b) * ℓ ≤ q) ∧
    ¬ Return.Exceeds n B v s₀ ℓ x w (3 * b * ℓ) ∧
    ¬ Return.ExceedsTwice n B v s₀ ℓ x w (0.995 * b * ℓ)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The connections hold about x, and fresh clocks within w of x put the field
in W with probability at least exp(−1.2 ℓ I(b)). -/
def Suitable (μ : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (I : ℝ → ℝ) (W : Set ClockField)
    (v : ℝ) (s₀ ℓ : Time) (x : ℤ) (w : ℕ) (b C : ℝ) (ω : Ω) : Prop :=
  ConnectedSlab (N ω) (M ω) v s₀ ℓ x (w+1) (b / (10^5 * (1+v))) C ∧
  ENNReal.ofReal (Real.exp (-(1.2 * ℓ * I b))) ≤
    μ {ω' | BoxRedraw.redraw {z | |z - x| ≤ (w:ℤ)} s₀ (s₀ + ℓ)
      (fieldOf (N ω) (M ω)) (fieldOf (N ω') (M ω')) ∈ W}

/-- E:fixed-lengths and the other bounds on the gain b, the width w and the
length ℓ at the allowance h. -/
def Lengths (I : ℝ → ℝ) (ρ η L C h b : ℝ) (w ℓ : ℕ) : Prop :=
  0 < b ∧ b ≤ 1/2 ∧ h^(-ρ) ≤ b ∧ 1 ≤ w ∧ (w:ℝ) + 1 ≤ h ∧ 1 ≤ ℓ ∧
  L * h ≤ b * ℓ ∧ b * ℓ ≤ 2 * L * h ∧
  h^(1/2 : ℝ) ≤ ℓ * I b ∧ ℓ * I b ≤ C * h^(1-η)

end Slab

open Slab Rate

/-- The path part, for any local test U of the slab starts. Every nearly best
continuation from (s,i) has a slab whose starting site passes U, with small
displacement and reward at most (v+δ)ℓ. The e-th test has radius C 2^e kℓ. -/
def SlabPath (α : unitInterval) : Prop :=
  ∀ C₃ E : ℝ, 1 ≤ C₃ → 0 < E → ∃ D : ℝ, 0 < D ∧ ∀ om : ℝ, 0 < om → om < 1 →
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
      let v := velocity μ N (marks ∘ M) 0
      ∀ ℓ k : ℕ, 1 ≤ ℓ → 1 ≤ k → ∀ s : Time, ((k * ℓ : ℕ) : Time) ≤ s → ∀ (i : ℤ) (δ g : ℝ),
        0 < δ → δ ≤ 1 → 0 ≤ g → C * g ≤ δ^D * (k * ℓ) → C * Real.log (2 + k * ℓ) ≤ δ^D * ℓ →
      ∀ U : ℕ → ℤ → Set ClockField,
        (∀ j < k, ∀ x, IsLocal (box (level s ℓ j) ℓ x (C₃ * ℓ)) (U j x) ∧
          μ {ω | fieldOf (N ω) (M ω) ∈ U j x} ≤ ENNReal.ofReal (Real.exp (-(δ^E * ℓ)))) →
      let R := fun e : ℕ => (2:ℝ)^e * (k * ℓ)
      ∃ F : ℕ → Set ClockField,
        (∀ e, IsLocal (box s (C * R e).toNNReal i (C * R e)) (F e) ∧
          μ {ω | fieldOf (N ω) (M ω) ∈ F e} ≤
            ENNReal.ofReal (C * (1 + R e)^C * Real.exp (-(c * δ^D * (R e)^(1-om))))) ∧
        ∀ᵐ ω ∂μ, (∀ e, fieldOf (N ω) (M ω) ∉ F e) →
          ∀ x q : ℕ → ℤ, Chain (N ω) (M ω) s ℓ k g i x q →
            ∃ j < k, fieldOf (N ω) (M ω) ∉ U j (x j) ∧
              |(x (j+1) : ℝ) - x j| ≤ δ * ℓ ∧ (q j : ℝ) ≤ (v + δ) * ℓ

/-- The regular region, as a list of tests with no gate. C₅ comes before the
size of the region. -/
def SlabRegion (α : unitInterval) : Prop :=
  ∃ C₅ : ℝ, 1 ≤ C₅ ∧ ∀ om : ℝ, 0 < om → om < 1 → ∀ C₄ Q : ℝ, 1 ≤ C₄ → 1 ≤ Q →
    ∃ c₀ K c H : ℝ, 0 < c₀ ∧ 1 ≤ K ∧ 0 < c ∧ 1 ≤ H ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
      ∀ (h : ℝ) (R s : Time) (i : ℤ), H ≤ h → h ≤ R → (R:ℝ) ≤ h^Q → R ≤ s →
        ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
          Redraw.TestList μ N M s i om c₀ K c h lev u z (fun _ => univ) F ∧
          ∀ᵐ ω ∂μ, fieldOf (N ω) (M ω) ∉ Redraw.failed s (fun _ => univ) F →
            Smooth (N ω) (M ω) s R i (C₄ * R) h C₅

/-- The two tests of one site, with the choice of lengths. The powers E and the
radius C₃ come before the power ρ of h that bounds the gain from below. -/
def SlabReturn (α : unitInterval) (I : ℝ → ℝ) : Prop :=
  ∃ E C₃ : ℝ, 0 < E ∧ 1 ≤ C₃ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/4 → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ L : ℝ, 1 ≤ L → ∃ C H : ℝ, 1 ≤ C ∧ 1 ≤ H ∧ ∀ h : ℝ, H ≤ h →
    ∃ (b : ℝ) (w ℓ : ℕ), Lengths I ρ η L C h b w ℓ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
      let v := velocity μ N (marks ∘ M) 0
      ∀ (s₀ : Time) (x : ℤ), ∃ W U : Set ClockField,
        IsLocal (box (s₀ + ℓ) ℓ x (C₃ * ℓ)) W ∧ IsLocal (box (s₀ + ℓ) ℓ x (C₃ * ℓ)) U ∧
        Wins W v s₀ ℓ x w b ∧
        μ {ω | fieldOf (N ω) (M ω) ∈ U} ≤ ENNReal.ofReal (Real.exp (-(b^E * ℓ))) ∧
        ∀ᵐ ω ∂μ, fieldOf (N ω) (M ω) ∉ U → Suitable μ N M I W v s₀ ℓ x w b C₃ ω

/-- L:fixed-slab in the form used for the contacts of one and of two sources.
The tests are listed about (s,i), and the slabs start at a time s₁ at most
3h + 5 below s. L is the constant A_len. It comes after η, C₅ and the power P₀
that bounds the region, so the caller can choose it against its own losses. -/
def SlabWinner (α : unitInterval) : Prop :=
  ∃ (I : ℝ → ℝ) (η C₃ C₅ : ℝ), RateBasics.{u} α I ∧ 0 < η ∧ η < 1 ∧ 1 ≤ C₃ ∧ 1 ≤ C₅ ∧
    ∀ om : ℝ, 0 < om → om < 1 → ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ L C₄ : ℝ, 1 ≤ L → 1 ≤ C₄ →
    ∃ c₀ K c C H : ℝ, 0 < c₀ ∧ 1 ≤ K ∧ 0 < c ∧ 1 ≤ C ∧ 1 ≤ H ∧
    ∀ h : ℝ, H ≤ h → ∃ (b : ℝ) (w ℓ k : ℕ), Lengths I (1/4) η L C h b w ℓ ∧ 1 ≤ k ∧
      let R : Time := ((k * ℓ : ℕ) : Time) + (3 * h + 5).toNNReal
      (R:ℝ) ≤ h^P₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
      let v := velocity μ N (marks ∘ M) 0
      ∀ s s₁ : Time, R ≤ s → s₁ ≤ s → (s:ℝ) ≤ s₁ + (3 * h + 5) → ∀ i : ℤ,
      ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField)
        (W : ℕ → ℤ → Set ClockField),
        Redraw.TestList μ N M s i om c₀ K c h lev u z (fun _ => univ) F ∧
        (∀ j < k, ∀ x, IsLocal (box (level s₁ ℓ j) ℓ x (C₃ * ℓ)) (W j x) ∧
          Wins (W j x) v (level s₁ ℓ (j+1)) ℓ x w b) ∧
        ∀ᵐ ω ∂μ, fieldOf (N ω) (M ω) ∉ Redraw.failed s (fun _ => univ) F →
          Smooth (N ω) (M ω) s R i (C₄ * R) h C₅ ∧
          ∀ x q : ℕ → ℤ, Chain (N ω) (M ω) s₁ ℓ k h i x q →
            (∀ j ≤ k, |(x j : ℝ) - i| ≤ C₅ * (k * ℓ + h)) ∧
            ∃ j < k, Suitable μ N M I (W j (x j)) v (level s₁ ℓ (j+1)) ℓ (x j) w b C₃ ω ∧
              |(x (j+1) : ℝ) - x j| ≤ b / 10^5 * ℓ ∧ (q j : ℝ) ≤ (v + b / 10^5) * ℓ

/-- The producers. -/
def SlabPathSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PriceSlopes.{u} α → LocalCover.{u} α → PowerSegment.{u} α →
    SlabPath.{u} α

def SlabRegionSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → LocalCover.{u} α → SlabRegion.{u} α

def SlabReturnSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PowerConnection.{u} α →
    ∀ I : ℝ → ℝ, RateBasics.{u} α I →
      (∃ σ c C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < c ∧ 0 < C ∧ PowerBounds I σ c C) → Doubling I →
      PowerReturn.{u} α I → SlabReturn.{u} α I

def SlabWinnerSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → SlabPath.{u} α → SlabRegion.{u} α →
    ∀ I : ℝ → ℝ, RateBasics.{u} α I → SlabReturn.{u} α I → SlabWinner.{u} α

end TetrominoDeposition.Cell
