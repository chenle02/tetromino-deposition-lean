/-
Le Chen. Conditional uniform exchange and its specialization. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ordered.InterfacesTarget
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n r a β γ K B : ℝ} {b : ℕ}

/-- Starting list with deterministic offers and a singleton at offer zero.
Use a finite index type so even repeated starting sites are allowed. -/
structure Offers where
  size : ℕ
  nonempty : 0 < size
  site : Fin size → ℤ
  offer : Fin size → ℝ
  j : ℤ

def Offers.allowed (u : Offers) (n W g : ℝ) : Prop :=
  (u.j = 0 ∨ ∃ i, u.site i = 0) ∧ ∀ i, u.site i < u.j ∧
    n ^ (-g) * W / 4 ≤ (u.j : ℝ) - u.site i ∧
    (u.j : ℝ) - u.site i ≤ 4 * n ^ g * W

/-- Number of integers in the closed interval of log-base-two radii. -/
def dyadicCount (n r : ℝ) : ℕ :=
  ⌊(1-r/4) * Real.log n / Real.log 2⌋₊ + 1 - ⌈(1-r/2) * Real.log n / Real.log 2⌉₊

structure Totals where
  x : ℝ
  y : ℝ
  bulkX : ℝ
  bulkY : ℝ

def totals {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c : ℝ)
    (e : Experiment Ω) : Totals := ⟨e.fullX, e.fullY, e.bulkX P c, e.bulkY P c⟩

/-- Values at fixed sticky fraction, indexed by n, horizon N, radius
parameter r and offers. The gap restriction is on the domain of the estimate. -/
abbrev Table := ℕ → ℝ → ℝ → Offers → Totals

/-- Bounds before absorbing multiplicative constants or rounding errors.
β is the requested one-copy total mass exponent. -/
structure Estimates (n a β K B η c M S D R : ℝ) : Prop where
  pos : 0 ≤ η ∧ 0 ≤ c ∧ 0 ≤ M ∧ 0 ≤ S ∧ 0 ≤ D
  shell : η ≤ K * n ^ (-20 : ℝ)
  volume : c ≤ K * n ^ (11/2 : ℝ)
  envelope : M ≤ K * Real.log n ^ B
  total : S ≤ K * n ^ β
  discarded : D ≤ K * n ^ (-a)
  restored : R ≤ K * n ^ (-a)

/-- Realize the two pairs of integral values on the same spaces, with
the two independent experiments of the six-interface reduction. -/
def Supplied.{u,v,s,t,y} (n r ε C q a β K B : ℝ) (b : ℕ) (z₁ z₂ : Totals) : Prop :=
  let m := dyadicCount n r
  ∃ (η c M S D R : ℝ), Estimates n a β K B η c M S D R ∧
  ∃ (O : Type u) (X : Type v) (F : Type s) (A : Type t) (Y : Type y)
    (_o : MeasurableSpace O) (_x : MeasurableSpace X) (_f : MeasurableSpace F)
    (_a : MeasurableSpace A) (τ : Measure O) (Q : Measure X) (ν : Measure F) (ρ : Measure A)
    (_τ : IsProbabilityMeasure τ) (_Q : IsProbabilityMeasure Q)
    (_ν : IsProbabilityMeasure ν) (_ρ : IsProbabilityMeasure ρ)
    (l r : Experiment (O × X)) (u₁ u₂ : ℝ)
    (T : Tests (Joint O X) m) (p : Fin m → Patch (Joint O X) F A Y),
    let P := τ.prod Q
    z₁ = totals P c l ∧ z₂ = totals P c r ∧
    TimeInput l P c M S R u₁ ∧ TimeInput r P c M S R u₂ ∧
    OutsideInput l P c R u₁ ∧ OutsideInput r P c R u₂ ∧
    DiscardInput l P c D ∧ DiscardInput r P c D ∧
    (∀ z, (rearrange z).1 ∉ l.bad → (rearrange z).2 ∉ r.bad →
      0 < mass (paired l r) z → z ∈ T.V) ∧
    Locality (τ.prod τ) (Q.prod Q) ν ρ (paired l r) T p b q ∧
    Shells (τ.prod τ) (Q.prod Q) T p b C q ε η ∧
    (∀ i, (p i).Windows (jointLaw τ Q) (paired l r)) ∧
    Options T p ∧ Meetings T ∧ Matching (τ.prod τ) (Q.prod Q) ν ρ T p C q ε

/-- Uniform inputs after fixing the window geometry. The tolerance is
chosen before C, q and b. The loss exponent a is independent of β. -/
def Inputs.{u,v,s,t,y} (W : ℕ → ℝ) (I : Table) (r ζ g : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ C q : ℝ, 0 < C ∧ 0 < q ∧
  ∃ (b : ℕ) (a : ℝ), 0 < b ∧ 0 < a ∧
  ∀ β : ℝ, 0 < β →
  ∃ K B : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ l h : Offers, l.allowed n (W n) g → h.allowed n (W n) g →
      let N := (n : ℝ) ^ (1+ζ)
      Supplied.{u,v,s,t,y} n r ε C q a β K B b (I n N r l) (I n N r h)

def UniformExchange (W : ℕ → ℝ) (I : Table) (r ζ g : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ l h : Offers, l.allowed n (W n) g → h.allowed n (W n) g →
      let N := (n : ℝ) ^ (1+ζ)
      let z := I n N r l
      let z' := I n N r h
      |z.bulkX * z'.bulkY - z.bulkY * z'.bulkX| ≤ 18 * (n : ℝ) ^ (-γ) ∧
      |z.x * z'.y - z.y * z'.x| ≤ 18 * (n : ℝ) ^ (-γ)

/-- Conditional versions of P:tt-exchange and P:tt-weights. In the second
part only the six-interface realization for the chosen parameters is needed. -/
def ConditionalFamily.{u,v,s,t,y} : Prop :=
  WeightParameters ∧
  ∀ (W : ℕ → ℝ) (I : Table) (a₀ b₀ c₁ : ℝ), 0 < a₀ → 2*b₀ < 1 → 0 < c₁ →
    let e := min a₀ (1-2*b₀)
    (∀ r ζ g : ℝ, 0 < r → r < min (1/2) (2*c₁/3) → 0 < ζ → ζ ≤ r →
      0 < g → g ≤ e * min (r/16) (ζ/8) →
      Inputs.{u,v,s,t,y} W I r ζ g → UniformExchange W I r ζ g) ∧
    (let r := min (1/4) (c₁/3)
     let g := e*r/16
     Inputs.{u,v,s,t,y} W I r r g → UniformExchange W I r r g)

end TetrominoDeposition.Ordered
