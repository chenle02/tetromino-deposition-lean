/-
Le Chen. T:sh-order. Gains from an independent profile, distant inputs and whole
paths, for a move reward ρ in [0,1]. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.SlabPathTarget
public import TetrominoDeposition.Endgame.LocalInputs

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- What is used of the scale b, at large integers t. -/
def SlabScale (b : ℝ → ℝ) (A t₀ : ℝ) : Prop :=
  ∀ t : ℕ, t₀ ≤ t → 1 ≤ b t ∧ b t ≤ t ∧ 1 ≤ b (2 * t) ∧ b (2 * t) ≤ A * b t

/-- Some path in (r,s] to y, for some r ≤ s, earns more than (s-r) v + z β - |x-y|/(2β). -/
def excess (ρ v : ℝ) (n : Counts) (s : Time) (y : ℤ) (β z : ℝ) : Prop :=
  ∃ r : Time, r ≤ s ∧ ∃ (x : ℤ) (q : ℝ), best ρ n full r s x y = ↑q ∧
    z * β < q - ((s : ℝ) - r) * v + distance x y / (2 * β)

/-- The two tails of the book at the horizon 2t, for one deterministic output (s,y). The penalty
holds for all cuts r ≤ s together, the lower tail at the age s only. -/
def SlabTails (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) (P : Measure Ω) (N : Ω → Counts) : Prop :=
  ∀ t : ℕ, t₀ ≤ t → ∀ s : Time, s ≤ 2 * (t : Time) → ∀ (y : ℤ) (z : ℝ), 1 ≤ z →
    P.real {ω | excess ρ v (N ω) s y (b (2 * t)) z} ≤ C * Real.exp (-(c * z)) ∧
    P.real {ω | z * b (2 * t) < s * v - run ρ (N ω) full 0 0 s y} ≤ C * Real.exp (-(c * z))

/-- The profile and the clocks are independent, the profile first. -/
def gainAt (ρ v : ℝ) (N : Ω → Counts) (s : Time) (y : ℤ) (w : Profile ℝ × Ω) : ℝ :=
  slabGain ρ v (N w.2) full s y w.1

def lossAt (ρ : ℝ) (N : Ω → Counts) (k : Cut) (s : Time) (y : ℤ) (r : ℝ) (w : Profile ℝ × Ω) : ℝ :=
  run ρ (N w.2) full 0 w.1 s y - boxed ρ k y r (N w.2) full s w.1

def exitAt (ρ : ℝ) (N : Ω → Counts) (k : Cut) (s : Time) (y : ℤ) (r : ℝ) : Set (Profile ℝ × Ω) :=
  {w | exits ρ k y r (N w.2) full s w.1}

/-- A bound for every clock space with these tails, for all integers t ≥ t₁, all real ages
s ≤ 2t and all sites y. -/
def OnSlabs (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ t₁ : ℝ)
    (Q : ∀ (Ω : Type u) [MeasurableSpace Ω], Measure Ω → (Ω → Counts) → ℕ → Time → ℤ → Prop) :
    Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → SlabTails ρ v b C c t₀ P N →
    ∀ t : ℕ, t₁ ≤ t → ∀ s : Time, s ≤ 2 * (t : Time) → ∀ y : ℤ, Q Ω P N t s y

/-- ‖Γ_s(y;X)‖_q ≤ K b(t), in the form of a q-th moment. -/
def GainMoments (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) (μ : Gaussian.Law) : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∃ K t₁ : ℝ, 0 < K ∧
    OnSlabs.{u} ρ v b C c t₀ t₁ fun _ _ P N t s y =>
      Moment (μ.prod P) (gainAt ρ v N s y) q K (b t)

/-- A winning input beyond m b(t)² has probability at most K m^(-M). -/
def DistantInputs (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) (μ : Gaussian.Law) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ K t₁ : ℝ, 0 < K ∧
    OnSlabs.{u} ρ v b C c t₀ t₁ fun _ _ P N t s y => ∀ m : ℝ, 1 ≤ m →
      (μ.prod P).real (exitAt ρ N .start s y (m * b t ^ 2)) ≤ K * m ^ (-M)

/-- With m ≥ a t^ε, restricting the input or the whole path has a cost smaller than any power
of t, both in probability and in each fixed norm. -/
def ConfinedPaths (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) (μ : Gaussian.Law) : Prop :=
  ∀ a ε q M : ℝ, 0 < a → 0 < ε → 1 ≤ q → 0 < M → ∃ K t₁ : ℝ, 0 < K ∧
    OnSlabs.{u} ρ v b C c t₀ t₁ fun _ _ P N t s y =>
      ∀ m : ℝ, a * (t : ℝ) ^ ε ≤ m → ∀ k : Cut,
        (μ.prod P).real (exitAt ρ N k s y (m * b t ^ 2)) ≤ K * (t : ℝ) ^ (-M) ∧
        Moment (μ.prod P) (lossAt ρ N k s y (m * b t ^ 2)) q K ((t : ℝ) ^ (-M))

/-- Unit W4. The law μ of the profile is that of P or of the walk G. The constants depend on it
and on the constants of the inputs, not on the clock space. -/
def SlabRestriction : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (v : ℝ) (b : ℝ → ℝ) (A C c t₀ : ℝ), 1 ≤ A → 0 < C → 0 < c →
    SlabScale b A t₀ → ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ], Oscillation μ →
      GainMoments.{u} ρ v b C c t₀ μ ∧ DistantInputs.{u} ρ v b C c t₀ μ ∧
        ConfinedPaths.{u} ρ v b C c t₀ μ

end TetrominoDeposition.Sh
