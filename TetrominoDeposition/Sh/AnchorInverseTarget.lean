/-
Le Chen. T:sh-order. Inverse scale, path and gradient bounds, V2 of P:sh-variance.
Book, Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorStrictTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Sh

open Graphical Speed

universe u

/-- The unique positive root at each positive duration, with the growth properties of Chapter 20.
The width is b(t)². -/
def AnchorInverse (g b : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t →
    0 < b t ∧ t * (g (1 / b t) - g 0) = b t ∧
    ∀ a : ℝ, 0 < a → t * (g (1 / a) - g 0) = a → a = b t) ∧
  ContinuousOn b (Ioi 0) ∧ StrictMonoOn b (Ioi 0) ∧ Tendsto b atTop atTop ∧
  AntitoneOn (fun t => b t ^ 2 / t) (Ioi 0)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The output time s is fixed. One event tests all earlier cuts r
and all finite passages from x to an output y in J. -/
def inverseExcess (n : Counts) (s : Time) (J : Set ℤ) (v B z : ℝ) : Prop :=
  ∃ r : Time, r ≤ s ∧ ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ),
    best 1 n full r s x y = ↑q ∧
    z * B < q - ((s : ℝ) - r) * v + |(x : ℝ) - y| / (2 * B)

/-- E:sh-variance-3, first two lines, at the scale of horizon T.
For a shorter terminal time use the corresponding suffix of length s.
The lower tail tests only one duration and one output at a time. -/
def AnchorInverseTails (P : Measure Ω) (N : Ω → Counts) (v : ℝ) (b : ℝ → ℝ)
    (C c t₀ : ℝ) : Prop :=
  ∀ T : Time, t₀ ≤ (T : ℝ) → ∀ s : Time, s ≤ T → ∀ z : ℝ, 1 ≤ z →
    let B := b T
    (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ 2 * B ^ 2) →
      let E := {ω | inverseExcess (N ω) s J v B z}
      NullMeasurableSet E P ∧ P.real E ≤ C * Real.exp (-(c * z))) ∧
    ∀ y : ℤ,
      let E := {ω | z * B < (s : ℝ) * v - run 1 (N ω) full 0 0 s y}
      NullMeasurableSet E P ∧ P.real E ≤ C * Real.exp (-(c * z))

/-- A slab of duration t starting at a, recentered at output y.
Only increments in (a,a+t] are read. -/
def anchorSlab (n : Counts) (a t : Time) (y : ℤ) : Counts :=
  fun i r => n (i + y) (a + min r t) - n (i + y) a

/-- At fixed duration and direction, one slab record and one shared
coin determine a whole word. The direction flag true means positive. -/
abbrev AnchorPathRule := Time → Bool → Counts × Bool → List ℤ

/-- Path choices in V2. Measurability uses the fibres of the countable
word space. Z is input minus output, Q is the reward of this very word. -/
def AnchorChosenPaths (choose : AnchorPathRule) (v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) : Prop :=
  ∀ t : Time, t₀ ≤ (t : ℝ) →
    (∀ (dir : Bool) (w : List ℤ), MeasurableSet {p | choose t dir p = w}) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ (a : Time) (y : ℤ),
        let μ := P.prod (bernoulliMeasure true false unitInterval.half)
        let word := fun (dir : Bool) (p : Ω × Bool) =>
          choose t dir (anchorSlab (N p.1) a t y, p.2)
        let Z := fun dir p => (word dir p).sum
        let Q := fun dir p => reward 1 (word dir p)
        let B := b t
        let W := B ^ 2
        (∀ᵐ p ∂μ, ∀ dir, moves 1 (N p.1) full a y (Ioc a (a + t))
          (word dir p) (y + Z dir p) (Q dir p)) ∧
        (∀ dir, Integrable (fun p => (Z dir p : ℝ)) μ) ∧
        c * W ≤ (∫ p, (Z true p : ℝ) ∂μ) ∧ (∫ p, (Z false p : ℝ) ∂μ) ≤ -(c * W) ∧
        ∀ dir,
          let E := fun p => Real.exp (c * (|(Z dir p : ℝ)| / W +
            max ((t : ℝ) * v - Q dir p) 0 / B))
          Integrable E μ ∧ (∫ p, E p ∂μ) ≤ C

/-- E:sh-variance-3, last line. Use the same clocks for both evolutions
and the independent pinned profile from E3. -/
def AnchorGradientBound (P : Measure Ω) (N : Ω → Counts) (ν : Measure (Profile ℝ))
    (b : ℝ → ℝ) (C t₀ : ℝ) : Prop :=
  ∀ t : Time, t₀ ≤ (t : ℝ) →
    let D := fun p : Profile ℝ × Ω =>
      |grad (run 1 (N p.2) full 0 p.1 t) 0 - anchorBond N t 0 0 p.2|
    Integrable D (ν.prod P) ∧ (∫ p, D p ∂ν.prod P) ≤ C / b t

/-- **V2 of P:sh-variance.** The path rules precede the stationary law
and work on every realization of the square clocks. -/
def AnchorInverseScale : Prop :=
  ∃ g b : ℝ → ℝ, AnchorInverse g b ∧
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < t₀ ∧
      ∃ choose : AnchorPathRule, AnchorChosenPaths.{u} choose (g 0) b C c t₀ ∧
        ∃ ν : Measure (Profile ℝ),
          AnchorAttains.{u} 0 ν ∧ AnchorGain.{u} (g 0) ν ∧ CommonPast.{u} 0 ν ∧
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            anchorSpeed P N = g ∧ AnchorInverseTails P N (g 0) b C c t₀ ∧
            AnchorGradientBound P N ν b C t₀

end TetrominoDeposition.Sh
