/-
Le Chen. T:sh-order, P:sh-chord U2, unit B1. Lists and fast paths in a small box. Statement
only. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### E:sh-chord-7. All real durations here are in units of the chord clock. -/

/-- The nonnegative excess over the sites of absolute value at most r. -/
def X (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks) (v r : ℝ) (ω : Ω) : ℝ :=
  ⨆ y : Finset.Icc (-(⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ), max (chordScore μ N B r 0 y ω - r * v) 0

/-- The nonnegative shortfall at zero. -/
def Y (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks) (v r : ℝ) (ω : Ω) : ℝ :=
  max (r * v - chordScore μ N B r 0 0 ω) 0

/-- The larger of the two 80th norms. Finiteness is part of `Sizes`. -/
def pairNorm (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (v r : ℝ) : ℝ :=
  max (eLpNorm (X μ N B v r) 80 P).toReal (eLpNorm (Y μ N B v r) 80 P).toReal

def sizeAt (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (v r : ℝ) : ℝ :=
  r ^ (-(1/16) : ℝ) * pairNorm μ P N B v r

/-- K(T) uses every real duration in [1,T]. -/
def K (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (v T : ℝ) : ℝ :=
  max 1 (sSup (sizeAt μ P N B v '' Icc 1 T))

/-- Mᵣ at horizon T. -/
def scale (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v T r : ℝ) : ℝ :=
  K μ P N B v T * r ^ (1/16 : ℝ)

/-- The supremum defining K is bounded above. The two norms and the mean deficit
are bounded by the same Mᵣ. -/
def Sizes (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (v : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T →
    BddAbove (sizeAt μ P N B v '' Icc 1 T) ∧
    ∀ r ∈ Icc 1 T,
      let M := scale μ P N B v T r
      MemLp (X μ N B v r) 80 P ∧ MemLp (Y μ N B v r) 80 P ∧
      1 ≤ M ∧ pairNorm μ P N B v r ≤ M ∧
      Integrable (chordScore μ N B r 0 0) P ∧
      r * v - (∫ ω, chordScore μ N B r 0 0 ω ∂P) ∈ Icc 0 M

/-! ### Lists of paths. Index the pieces in chronological order, ending at zero. -/

/-- A lower bound witnessed by a measurable subset of the event. -/
def AtLeast (P : Measure Ω) (a : ℝ) (event : Ω → Prop) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ a ≤ P.real E ∧ ∀ ω ∈ E, event ω

/-- The physical cut after j pieces, each of physical duration t. -/
def cut (t : Time) (j : ℕ) : Time := (j : ℝ≥0) * t

/-- x j is the physical input of piece j, x (j+1) its output, and q j its
ordinary integer reward. The reward may be that of any route through the piece. -/
def Chain (n : Counts) (b : Marks) (t : Time) (k : ℕ) (x q : ℕ → ℤ) : Prop :=
  x k = 0 ∧ ∀ j < k,
    q j ∈ Cell.weightsAt n b (cut t j) (cut t (j+1)) (x j) (x (j+1))

def disp (r : ℝ) (x : ℕ → ℤ) (j : ℕ) : ℝ := ((x j : ℝ) - x (j+1)) / r

def gain (v M r : ℝ) (q : ℕ → ℤ) (j : ℕ) : ℝ := ((q j : ℝ) - r * v) / M

def travel (r : ℝ) (k : ℕ) (x : ℕ → ℤ) : ℝ :=
  ∑ j ∈ Finset.range k, |disp r x j|

/-- Outside a set exponentially small in k r, every path satisfies the travel bound. -/
def TravelTail (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (D c : ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∀ k : ℕ, 1 ≤ k →
    P.real {ω | ∃ x q, Chain (N ω) (B ω) (chordTime μ r) k x q ∧ D * k < travel r k x} ≤
      D * Real.exp (-(c * k * r))

/-- E:sh-chord-8. One event controls every path. The constants D and C₀
precede the choice of ε. -/
def ListBounds (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v D C₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T → ∀ k : ℕ, 1 ≤ k →
    let M := scale μ P N B v T r
    AtLeast P (7/8) fun ω => ∀ x q, Chain (N ω) (B ω) (chordTime μ r) k x q →
      travel r k x ≤ D * k ∧
      (∑ j ∈ Finset.range k, max (gain v M r q j) 0) ≤ C₀ * k ∧
      (∑ j ∈ Finset.range k, max (|disp r x j| - 1) 0) ≤ ε * k

/-- A long path for the tilt L Mᵣ/r at a supporting slope p. L may be negative,
as in the slower selection of B2. The limit in k is taken at fixed r and T. -/
def TiltTest (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (g : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, IsChordSlope g p → ∀ r T L : ℝ, 1 ≤ r → r ≤ T →
    ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ k : ℕ in atTop,
      let M := scale μ P N B (g 0) T r
      AtLeast P (1-η) fun ω => ∃ x q, Chain (N ω) (B ω) (chordTime μ r) k x q ∧
        -ε * k ≤ ∑ j ∈ Finset.range k, (gain (g 0) M r q j + L * (disp r x j - p))

/-- E:sh-chord-10. The threshold for r precedes T. The threshold for k may
depend on r and T. -/
def FastPaths (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v C₀ : ℝ) : Prop :=
  ∀ L ε : ℝ, 1 < L → 0 < ε → ε < 1 →
    ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T → ∀ᶠ k : ℕ in atTop,
      let M := scale μ P N B v T r
      AtLeast P (3/4) fun ω => ∃ x q, Chain (N ω) (B ω) (chordTime μ r) k x q ∧
        -2 * ε * k ≤ (∑ j ∈ Finset.range k, gain v M r q j) ∧
        (∑ j ∈ Finset.range k, |disp r x j - 1|) ≤ (C₀ + 3) * k / L

/-! ### E:sh-chord-9. A fast path into a box with arbitrary left endpoint z. -/

/-- The normalized rewards of the fast input-output pairs, together with
the lower cutoff -b even when no such pair exists. -/
def offers (n : Counts) (m : Marks) (t : Time) (v M r ρ σ b : ℝ) (z : ℤ) : Set ℝ :=
  insert (-b) {a | ∃ y ∈ Icc z (z + (⌊ρ * r⌋₊ : ℤ)), ∃ x q : ℤ,
    (1-σ) * r ≤ (x : ℝ) - y ∧ Cell.passage n m 0 t x y = ↑q ∧
    a = ((q : ℝ) - r * v) / M}

/-- A(I), with I the box beginning at z. -/
def box (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks) (v M r ρ σ b : ℝ)
    (z : ℤ) (ω : Ω) : ℝ :=
  sSup (offers (N ω) (B ω) (chordTime μ r) v M r ρ σ b z)

/-- The maximum is attained almost surely, with positive part bounded in L⁸⁰.
For every fixed box ratio, speed tolerance and cutoff, the limiting estimates are
uniform in both the horizon and the location of the box. -/
def FastBoxes (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v : ℝ) : Prop :=
  ∀ ρ σ b : ℝ, 0 < ρ → ρ < 1/16 → 0 < σ → σ < 1 → 1 ≤ b →
    (∀ r T : ℝ, 1 ≤ r → r ≤ T → ∀ z : ℤ,
      let M := scale μ P N B v T r
      let A := box μ N B v M r ρ σ b z
      (∀ᵐ ω ∂P, IsGreatest (offers (N ω) (B ω) (chordTime μ r) v M r ρ σ b z) (A ω)) ∧
      Integrable A P ∧ MemLp (fun ω => max (A ω) 0) 80 P ∧
      eLpNorm (fun ω => max (A ω) 0) 80 P ≤ 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T → ∀ z : ℤ,
      let A := box μ N B v (scale μ P N B v T r) r ρ σ b z
      (-ε) ≤ (∫ ω, A ω ∂P) ∧ P.real {ω | A ω = -b} ≤ (1+ε) / b

/-- **B1.** Lists and fast boxes for the right edge. Only the last two clauses
need the support at 1. The other supporting slope is used for the slower choice
in B2. -/
def Boxes.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∃ D c C₀ : ℝ, 0 < D ∧ 0 < c ∧ 0 < C₀ ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
        let g := chordSpeed μ P N B
        Sizes μ P N B (g 0) ∧ TravelTail μ P N B D c ∧ ListBounds μ P N B (g 0) D C₀ ∧
        TiltTest μ P N B g ∧
        (IsChordSlope g 1 → FastPaths μ P N B (g 0) C₀ ∧ FastBoxes μ P N B (g 0))

end TetrominoDeposition.Sh.ChordEdge
