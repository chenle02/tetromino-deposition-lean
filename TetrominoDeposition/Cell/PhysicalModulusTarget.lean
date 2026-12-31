/-
Le Chen. B09 (L:tt-modulus and E:tt-bins): range and motion along physical routes, both launch
layers, slab-only Z* and exponential moments at larger parameters. Book, Chapter 16 (proof).
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioTarget
public import TetrominoDeposition.Cell.RestartTarget
public import TetrominoDeposition.Cell.PassageTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- Clipped record on the physical window (a, e], translated back to start at 0.
It depends only on launches in (a, e] and their marks; later marks are padded. -/
def modSlab (n : Counts) (b : Marks) (a e : Time) : Counts × Marks :=
  resumeAt a (stopped n b e)

/-- Ordinary split of a route word cs and weight q at physical cut r into
the later window Ioc r t (route ending at p from junction p) and earlier window
Ioc s r (route from input x to junction p). Junction p is the position before
reading the launch at r in backward order. -/
def modOrdCut (n : Counts) (b : Marks) (s t : Time) (cs : List ℤ) (x y q : ℤ)
    (r : Time) (p : ℤ) : Prop :=
  ∃ (l es : List ℤ) (dB dA : ℤ),
    Route n b r y (Ioc r t) l p dB ∧
    Route n b s p (Ioc s r) es x dA ∧
    cs = l ++ es ∧ q = dA + dB

/-- Junction site p at cut r and layer bit e of the fixed route on (s, t].
Bit e = false is the ordinary split at r (before reading the launch at r in
backward order). Bit e = true is the other face of the cut: either the ordinary
split at r itself when r = s (left window endpoint fallback), or ordinary splits
at all intermediate r' in (r₀, r) eventually have the same junction p on the same
full route word cs and weight q (after reading the launch at r in backward order). -/
def modCutPos (n : Counts) (b : Marks) (s t : Time) (cs : List ℤ) (x y q : ℤ)
    (r : Time) (e : Bool) (p : ℤ) : Prop :=
  match e with
  | false => modOrdCut n b s t cs x y q r p
  | true =>
      (r = s ∧ modOrdCut n b s t cs x y q r p) ∨
      (∃ r₀ : Time, s ≤ r₀ ∧ r₀ < r ∧
        ∀ r' : Time, r₀ ≤ r' → r' < r → s ≤ r' →
          modOrdCut n b s t cs x y q r' p)

/-- Backward age l of physical cut time r in a window (s, s + D] with right end s + D. -/
def modBackAge (s D r : Time) : ℝ :=
  ((s + D : Time) : ℝ) - (r : ℝ)

/-- Set of normalized path objectives U + τ * (distance from output y) / W over
physical routes on (w, w+D] with output |y - z| ≤ W and all route junction sites p
across cuts and layer bits (no real sup; sSup is never used). Because U is fixed per
route and R is the max over finite route positions of |p - y|/W, the supremum of this
set is sup_{|x(0)-z| ≤ W} (U + τ R). -/
def modObjSet (n : Counts) (b : Marks) (w D : Time) (v0 Bs τ z : ℝ) : Set ℝ :=
  {u : ℝ | ∃ (x y q : ℤ) (cs : List ℤ) (r : Time) (e : Bool) (p : ℤ),
    Route n b w y (Ioc w (w + D)) cs x q ∧
    |(y : ℝ) - z| ≤ Bs ^ 2 ∧
    r ∈ Icc w (w + D) ∧
    modCutPos n b w (w + D) cs x y q r e p ∧
    u = ((q : ℝ) - (D : ℝ) * v0) / Bs + τ * (|(p : ℝ) - (y : ℝ)| / Bs ^ 2)}

/-- B09: Lemma L:tt-modulus (E:tt-modulus) with E:tt-bins and E:tt-strong in one def.
Constants a, c, C, t₀, θ₀, C₁ precede the marked space. Z z w D = F z w D (modSlab ...)
is measurable and slab-local on (w, w+D]. Simultaneous path and cut bounds hold a.s.
for each (z, w, D). Exponential moments are stated with measurable real majorants H
dominating every member of modObjSet a.s., bounded in lintegral (non-vacuous). -/
def PhysicalModulus : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) → ∀ (v B : ℝ → ℝ),
    PhysicalScaleProps v B →
    FixedTailBounds.{u} α v B →
    ScaleShortfallInput.{u} α v B →
    ∃ a c C t₀ θ₀ C₁ : ℝ, 0 < a ∧ a ≤ 1 / 4 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ t₀ ∧ 0 < θ₀ ∧ 0 < C₁ ∧
      (∀ (τ q : ℝ), 0 < τ → 0 < q → ∃ Cs ts : ℝ, 0 < Cs ∧ 1 ≤ ts ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          ∀ (z : ℝ) (w D : Time), ts ≤ (D : ℝ) → ∃ H : Ω → ℝ,
            Measurable H ∧
            (∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) (marks (M ω)) w D (v 0) (B (D : ℝ)) τ z →
              u ≤ H ω) ∧
            (∫⁻ ω, ENNReal.ofReal (Real.exp (q * H ω)) ∂P) ≤ ENNReal.ofReal Cs) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        ∃ F : ℝ → Time → Time → (Counts × Marks) → ℝ,
          (∀ z w D, Measurable (F z w D)) ∧
          (∀ (z : ℝ) (w D : Time), ∀ ω, 0 ≤ F z w D (modSlab (N ω) (marks (M ω)) w (w + D))) ∧
          (∀ (h : ℝ), 1 ≤ h → ∀ (z : ℝ) (w D : Time), t₀ ≤ (D : ℝ) →
            P.real {ω | h < F z w D (modSlab (N ω) (marks (M ω)) w (w + D))} ≤
              C * Real.exp (-(c * h))) ∧
          (∀ (z : ℝ) (w D : Time), t₀ ≤ (D : ℝ) →
            ∀ᵐ ω ∂P, ∀ (x y q : ℤ) (cs : List ℤ),
              Route (N ω) (marks (M ω)) w y (Ioc w (w + D)) cs x q →
              |(y : ℝ) - z| ≤ (B (D : ℝ)) ^ 2 →
              (∀ (r : Time) (e : Bool) (p : ℤ), r ∈ Icc w (w + D) →
                modCutPos (N ω) (marks (M ω)) w (w + D) cs x y q r e p →
                ((q : ℝ) - (D : ℝ) * (v 0)) / B (D : ℝ) +
                    c * (|(p : ℝ) - (y : ℝ)| / (B (D : ℝ)) ^ 2) ≤
                  F z w D (modSlab (N ω) (marks (M ω)) w (w + D))) ∧
              (∀ (r₁ r₂ : Time) (e₁ e₂ : Bool) (p₁ p₂ : ℤ),
                r₁ ∈ Icc w (w + D) → r₂ ∈ Icc w (w + D) →
                modBackAge w D r₁ ≤ modBackAge w D r₂ →
                modCutPos (N ω) (marks (M ω)) w (w + D) cs x y q r₁ e₁ p₁ →
                modCutPos (N ω) (marks (M ω)) w (w + D) cs x y q r₂ e₂ p₂ →
                ((q : ℝ) - (D : ℝ) * (v 0)) / B (D : ℝ) +
                    c * (|(p₂ : ℝ) - (p₁ : ℝ)| /
                      ((B (D : ℝ)) ^ 2 *
                        ((modBackAge w D r₂ - modBackAge w D r₁ + 1) / (D : ℝ)) ^ a)) ≤
                  F z w D (modSlab (N ω) (marks (M ω)) w (w + D))) ∧
          (∀ (m : ℕ), 1 ≤ m → ∀ (w d Dtot : Time), t₀ ≤ (d : ℝ) →
            (Dtot : ℝ) = (m : ℝ) * (d : ℝ) → ∀ τ : ℝ, 0 < τ →
            τ * (B (d : ℝ) / B (Dtot : ℝ)) ≤ c / 2 → ∀ z : ℝ,
            ∃ H : Ω → ℝ, Measurable H ∧
              (∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) (marks (M ω)) w Dtot (v 0) (B (Dtot : ℝ)) τ z →
                u ≤ H ω) ∧
              (∫⁻ ω, ENNReal.ofReal
                (Real.exp ((θ₀ / (B (d : ℝ) / B (Dtot : ℝ))) * H ω)) ∂P) ≤
                ENNReal.ofReal (C * (m : ℝ) * C₁ ^ m)))

end TetrominoDeposition.Cell
