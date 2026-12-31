/-
Le Chen. Statement only: L:mix-bins (E:mix-52, two bins), L:mix-cost
(E:mix-53, all pairs of sites in a slab) and L:mix-a44 (E:mix-55, the range and the cost of
every piece of a near maximizer), with constants common to all fractions 0 < α ≤ 1. Every
probability and every "almost every" is for the law of the clocks of X. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.JoinsTarget
public import TetrominoDeposition.Mix.PathCostTarget
public import TetrominoDeposition.Mix.TiltedTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Counts Marks Time)
open Ages (Diagram)
open Shells.Dual (phi values)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- A is the scale at every age from t₀ on. -/
def ScaleFrom (t₀ : ℝ) (A : ℝ → ℝ) : Prop := ∀ s : ℝ, t₀ ≤ s → IsScale X s (A s)

/-- A set of times between the ages r and f that decides at each end whether a launch at that very
time is read. -/
def Between (r f : ℝ) (w : Set Time) : Prop :=
  Ioo (X.physical r) (X.physical f) ⊆ w ∧ w ⊆ Icc (X.physical r) (X.physical f)

/-- A path over the times w, whose earliest age is r, from the output x back to the input y, with q
launches and the visited sites V. -/
def pieceOn (r : ℝ) (w : Set Time) (x y q : ℤ) (V : Set ℤ) (ω : S) : Prop :=
  Ring.Box.segment (X.N ω) (X.B ω) (X.physical r) w x y q V

/-- Every path from the output x at the age f to the input y at the age r, either layer at either
end, costs at least K. -/
def CostsAtLeast (r f : ℝ) (x y : ℤ) (K : ℝ) (ω : S) : Prop :=
  ∀ w, Between X r f w → ∀ (q : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω →
    K ≤ pathCost X (f - r) q

/-- The dual cost, continued linearly with the slope lam beyond the speed qs. -/
def cutDual (qs lam q : ℝ) : ℝ :=
  if |q| ≤ qs then phi X.speed q else lam * |q| - (X.speed lam - X.speed 0)

/-- The logarithmic budget of E:mix-53. Below the age t₀ the width does not change. -/
def costBudget (A : ℝ → ℝ) (t₀ T u z h : ℝ) (x y : ℤ) : ℝ :=
  u + Real.log (2 + T / max 1 h) +
    Real.log (2 + min |(x:ℝ) - z| |(y:ℝ) - z| / A (max T t₀) ^ 2)

/-- E:mix-53 for all subintervals of [e, e + T], all pairs of sites and either layer at each end. -/
def costsHold (A : ℝ → ℝ) (t₀ qs lam ε C : ℝ) (p : ℕ) (e T u z : ℝ) : Set S :=
  {ω | ∀ (r f : ℝ) (x y : ℤ), e ≤ r → r < f → f ≤ e + T →
    let h := f - r
    let V := costBudget A t₀ T u z h x y
    let E := C * A (max h t₀) * V ^ p
    CostsAtLeast X r f x y ((1 - ε) * (h * cutDual X qs lam (((x:ℝ) - y) / h)) - E) ω ∧
      (|(x:ℝ) - y| ≤ qs * h → C * V ^ p ≤ h →
        Connects X r f x y ((1 + ε) * (h * phi X.speed (((x:ℝ) - y) / h)) + E) ω)}

/-- The path of q launches from x to y over the times w is within E of the best among the paths from
the output x, or among those to the input y, or among those with both ends when these are at most ρ
apart. The end that is held fixed lies within R of z. -/
def NearBest (r : ℝ) (w : Set Time) (z R ρ E : ℝ) (x y q : ℤ) (ω : S) : Prop :=
  (|(x:ℝ) - z| ≤ R ∧ ∀ (y' q' : ℤ) (V : Set ℤ), pieceOn X r w x y' q' V ω →
    X.d * q' ≤ X.d * q + E) ∨
  (|(y:ℝ) - z| ≤ R ∧ ∀ (x' q' : ℤ) (V : Set ℤ), pieceOn X r w x' y q' V ω →
    X.d * q' ≤ X.d * q + E) ∨
  (min |(x:ℝ) - z| |(y:ℝ) - z| ≤ R ∧ |(x:ℝ) - y| ≤ ρ ∧
    ∀ (q' : ℤ) (V : Set ℤ), pieceOn X r w x y q' V ω → X.d * q' ≤ X.d * q + E)

/-- The three maxima of `NearBest` exist. -/
def BestExists (r : ℝ) (w : Set Time) (z R ρ : ℝ) (ω : S) : Prop :=
  (∀ x : ℤ, |(x:ℝ) - z| ≤ R → ∃ (y q : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω ∧
    ∀ (y' q' : ℤ) (V' : Set ℤ), pieceOn X r w x y' q' V' ω → q' ≤ q) ∧
  (∀ y : ℤ, |(y:ℝ) - z| ≤ R → ∃ (x q : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω ∧
    ∀ (x' q' : ℤ) (V' : Set ℤ), pieceOn X r w x' y q' V' ω → q' ≤ q) ∧
  ∀ x y : ℤ, min |(x:ℝ) - z| |(y:ℝ) - z| ≤ R → |(x:ℝ) - y| ≤ ρ →
    ∃ (q : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω ∧
      ∀ (q' : ℤ) (V' : Set ℤ), pieceOn X r w x y q' V' ω → q' ≤ q

/-- E:mix-55. The path from x to y over the times w is cut at two ages r' ≤ f' at least s apart,
with either layer at each cut: first the part after f', then the piece m, then the part before r'.
Each piece has range at most L A_l² and absolute cost at most L A_l, where l is its duration. -/
def PiecesBounded (A : ℝ → ℝ) (r s L : ℝ) (w : Set Time) (x y q : ℤ) (ω : S) : Prop :=
  ∀ (r' f' : ℝ) (m : Set Time), r ≤ r' → s ≤ f' - r' → Between X r' f' m → m ⊆ w →
    ∀ (i j q₁ q₂ q₃ : ℤ) (V₁ V₂ V₃ : Set ℤ),
      pieceOn X f' ((w ∩ Ici (X.physical f')) \ m) x i q₁ V₁ ω → pieceOn X r' m i j q₂ V₂ ω →
      pieceOn X r ((w ∩ Iic (X.physical r')) \ m) j y q₃ V₃ ω → q = q₁ + q₂ + q₃ →
        (∀ a ∈ V₂, ∀ b ∈ V₂, |(a:ℝ) - b| ≤ L * A (f' - r') ^ 2) ∧
          |pathCost X (f' - r') q₂| ≤ L * A (f' - r')

/-- The conclusion of L:mix-a44 on one sample, at once for all region factors D, all smallest
durations s that pass the size test, all intervals and all near maximizers. -/
def ordinaryHold (A : ℝ → ℝ) (t₀ K C : ℝ) (k n : ℕ) (e T u z : ℝ) : Set S :=
  {ω | ∀ D s : ℝ, 1 ≤ D → t₀ ≤ s →
    let L := u + Real.log (2 + T / s) + Real.log (2 + D)
    C * L ^ n ≤ s → ∀ r f : ℝ, e ≤ r → f ≤ e + T → s ≤ f - r → ∀ w, Between X r f w →
      BestExists X r w z (D * A T ^ 2) (K * A (f - r) ^ 2) ω ∧
      ∀ (x y q : ℤ) (V : Set ℤ), pieceOn X r w x y q V ω →
        NearBest X r w z (D * A T ^ 2) (K * A (f - r) ^ 2) (K * A s) x y q ω →
          PiecesBounded X A r s (C * L ^ k) w x y q ω}

end OneDiagram

/-- **L:mix-bins**, E:mix-52. Two bins of radius A², M intervals of length r apart in age and at
most D M A² in space: the least cost between any two of their sites is t φ up to ξ M A, where
t = M r. The supremum in φ is finite at all speeds that occur. -/
def UniformBins.{v} : Prop :=
  ∀ D ξ : ℝ, 0 < D → 0 < ξ → ∃ F c ν M₀ r₀ : ℝ,
    1 ≤ F ∧ 0 < c ∧ 0 < ν ∧ ν ≤ 1 ∧ 1 ≤ M₀ ∧ 1 ≤ r₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A M e z₁ z₂ : ℝ), r₀ ≤ r → M₀ ≤ M →
      IsScale X r A → 0 ≤ e → |z₁ - z₂| ≤ D * M * A ^ 2 →
        (∀ q : ℝ, |q| ≤ (D + 2) * (A ^ 2 / r) → BddAbove (values X.speed q)) ∧
        X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - z₂| ≤ A ^ 2 → |(y:ℝ) - z₁| ≤ A ^ 2 →
          let c₀ := M * r * phi X.speed (((x:ℝ) - y) / (M * r))
          CostsAtLeast X e (e + M * r) x y (c₀ - ξ * M * A) ω ∧
            Connects X e (e + M * r) x y (c₀ + ξ * M * A) ω} ≤ F * Real.exp (-(c * M ^ ν))

/-- **L:mix-cost**, E:mix-53. The first age t₀ comes first. The accuracy ε has its exponent p and
its age r₀. Each cutoff age rs ≥ r₀ has its constant C, and lam is any slope that attains φ at the
speed qs of rs. The good event is a measurable set G of records of the clocks in (e, e + T]. The
scale exists from t₀ on, so the bounds are not empty for any fraction. -/
def UniformCosts.{v} : Prop :=
  ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ (p : ℕ) (r₀ : ℝ), 1 ≤ p ∧ t₀ ≤ r₀ ∧
    ∀ rs : ℝ, r₀ ≤ rs → ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      (∃ A, ScaleFrom X t₀ A) ∧ ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
        let qs := A rs ^ 2 / rs
        (∀ q : ℝ, |q| ≤ qs → BddAbove (values X.speed q)) ∧
        (∃ lam : ℝ, lam * qs - (X.speed lam - X.speed 0) = phi X.speed qs) ∧
        ∀ lam : ℝ, lam * qs - (X.speed lam - X.speed 0) = phi X.speed qs →
          ∀ e T u z : ℝ, 0 ≤ e → 1 ≤ T → 1 ≤ u → ∃ G : Set (Counts × Marks), MeasurableSet G ∧
            let record := fun ω =>
              Cell.modSlab (X.N ω) (Cell.marks (X.B ω)) (X.physical e) (X.physical (e + T))
            (∀ᵐ ω ∂X.law, record ω ∈ G → ω ∈ costsHold X A t₀ qs lam ε C p e T u z) ∧
            X.law.real {ω | record ω ∉ G} ≤ C * Real.exp (-u)

/-- **L:mix-a44**, E:mix-55. The exponents k, n and g and the factor B come before K, and the
constant is B (1 + K)^g: its growth in K is polynomial, as P:mix-c3 needs. -/
def UniformOrdinary.{v} : Prop :=
  ∃ (t₀ B : ℝ) (k n g : ℕ), 1 ≤ t₀ ∧ 1 ≤ B ∧ ∀ K : ℝ, 1 ≤ K →
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      (∃ A, ScaleFrom X t₀ A) ∧ ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
        ∀ e T u z : ℝ, 0 ≤ e → t₀ ≤ T → 1 ≤ u →
          X.law.real (ordinaryHold X A t₀ K (B * (1 + K) ^ g) k n e T u z)ᶜ ≤
            B * (1 + K) ^ g * Real.exp (-u)

/-- L:mix-bins from the scale, L:mix-a7 (through L:mix-a33), L:mix-a36, E:mix-49 and E:mix-51. -/
def BinsSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDisplacement.{v} → UniformLongJoins.{v} →
    UniformTiltedMean.{v} → UniformTiltedBound.{v} → UniformBins.{v}

/-- L:mix-cost from the bins. The redraw bound (L:mix-redraw) is proved, so it is not an input. -/
def CostSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDisplacement.{v} → UniformJoins.{v} →
    UniformTiltedBound.{v} → UniformBins.{v} → UniformCosts.{v}

/-- L:mix-a44 from the cost bounds alone. -/
def OrdinarySupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformCosts.{v} → UniformOrdinary.{v}

end TetrominoDeposition.Mix
